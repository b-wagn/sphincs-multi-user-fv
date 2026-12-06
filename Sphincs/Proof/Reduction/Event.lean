import Sphincs.Proof.Reduction.Breaks
import Sphincs.Proof.Reduction.Uniform

/-!
# What a won game implies

The game with the keys of a table ends in a state of the simulator: the log of its answers, the
flag, the values that were revealed and the cache of the random oracle. `Event` is what a won
game implies about this state, unless a guess at a hidden value was right:

* an answer of the random oracle met a target: the flag is set;
* the first valid encoding of a WOTS+C key is also the encoding of another counter, or the
  answer of the random oracle to another payload under the address of its encodings
  (`EncColl`);
* the digest of the forgery is not the digest of a signature of its message, and the signatures
  in its instance cover what it selects (`Covered`).

The event speaks about the state only, not about the table.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

/-! ## The hash function of a log -/

/-- The hash function that answers as a log does. -/
def logFun (ℓ : Bytes → Option HashOutput) : HashFun := fun x => (ℓ x).getD default

theorem logFun_of_some {ℓ : Bytes → Option HashOutput} {x : Bytes} {y : HashOutput}
    (h : ℓ x = some y) : logFun ℓ x = y := by
  unfold logFun
  rw [h]
  rfl

/-- A program with hash calls only has the same value and hashes the same inputs under two hash
functions that agree on these inputs. -/
theorem Agrees.congr {α : Type} {x : OracleComp OracleWorld α} {y : Det α} (h : Agrees x y)
    {H H' : HashFun} (hH : ∀ input ∈ log H y, H' input = H input) :
    eval H' y = eval H y ∧ log H' y = log H y := by
  obtain ⟨program, -, rfl⟩ := h
  induction program using OracleComp.inductionOn with
  | pure a => simp
  | query_bind input rest ih =>
    have hdet : hashImpl Det input = (Hashing.hash input : Det HashOutput) := rfl
    simp only [simulateQ_bind, simulateQ_spec_query] at hH ⊢
    rw [hdet, log_bind, log_hash, eval_hash] at hH
    have hin : H' input = H input := hH input (by simp)
    obtain ⟨hval, hlog⟩ := ih (H input) fun input' hmem => hH input' (by simp [hmem])
    rw [hdet, eval_bind, eval_bind, eval_hash, eval_hash, log_bind, log_bind, log_hash, log_hash,
      eval_hash, eval_hash, hin]
    exact ⟨hval, congrArg _ hlog⟩

/-! ## The event -/

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {N : ℕ}

/-- The encoding `d` of the key with the counter `c` is revealed and valid, and the encodings
with smaller counters are revealed and not valid. -/
def FirstValid (known : ∀ c, Option ((hypertree hp S).Val N c)) (u : Fin N) (key : KeyAt p)
    (c : Counter) (d : Digest) : Prop :=
  known (encC u key c) = some d ∧ (validDigits p d).isSome = true ∧
    ∀ k < c.toNat, ∃ d' : Digest, known (encC u key (BitVec.ofNat 32 k)) = some d' ∧
      validDigits p d' = none

/-- **A collision with a signed encoding.** The first valid encoding of a key of a user is also
the encoding with another counter, or the first half of the answer of the random oracle to a
payload under the address of the encodings of the key. The payload is not 36 bytes long: the
input is no call of a message digest. -/
def EncColl (known : ∀ c, Option ((hypertree hp S).Val N c))
    (cache : Eager.Cache Bytes HashOutput) : Prop :=
  ∃ (u : Fin N) (key : KeyAt p) (c : Counter) (d : Digest), FirstValid known u key c d ∧
    ((∃ c' : Counter, c' ≠ c ∧ known (encC u key c') = some d) ∨
      ∃ (P : Digest) (payload : Bytes) (y : HashOutput), payload.length ≠ 36 ∧
        known (Layout.halfC (Layout.paramNode (L := hypertree hp S) u) 0) = some P ∧
        cache (Hashing.tweakableInput P
          (WotsC.address key.layer.val key.tree.val key.leaf.val .wotsEncoding) payload) = some y ∧
        firstHalf y = d)

/-- The counter `c` gives the first valid encoding of a key of a user, in a table. -/
def FirstValidT (T : (hypertree hp S).Table N) (u : Fin N) (key : KeyAt p) (c : Counter) : Prop :=
  (validDigits p (T (encC u key c))).isSome = true ∧
    ∀ k < c.toNat, validDigits p (T (encC u key (BitVec.ofNat 32 k))) = none

/-- No encoding of a key of a user is the first valid encoding of the same key of another user
with the same parameter. Otherwise the signature of the one under this key would sign what the
other signs. -/
def NoEncClash (T : (hypertree hp S).Table N) : Prop :=
  ∀ u v : Fin N, u ≠ v → Layout.param T u = Layout.param T v →
    ∀ (key : KeyAt p) (c c' : Counter), FirstValidT T u key c →
      (T (encC v key c') : Digest) ≠ T (encC u key c)

/-- **The digest of the forgery is covered.** Under the log `ℓ` of the answers: every call of
the digest of the forgery was answered; no signature that the game gave for the request of the
forgery has its randomizer; and the selections that the game opened in the instance of the
digest, for the user of the forgery, cover what the digest selects. -/
def Covered (Snd : F.Sound) (pk : Fin N → PublicKey) (o : Outcome p F N)
    (ℓ : Bytes → Option HashOutput) : Prop :=
  (∀ input ∈ log (logFun ℓ) (MessageDigest.digest p F (pk o.1.1.user) o.1.1.message
      o.1.1.signature.randomizer), (ℓ input).isSome = true) ∧
    (¬ ∃ entry ∈ o.2.signed, entry.1 = o.1.1.request ∧
      ∃ sig, entry.2 = some sig ∧ sig.randomizer = o.1.1.signature.randomizer) ∧
    Snd.Covers
      (o.2.opened.filterMap fun e =>
        if e.1 = o.1.1.user ∧ e.2.1.val = digestIndex (logFun ℓ) p F (pk o.1.1.user)
          o.1.1.message o.1.1.signature.randomizer then some e.2.2 else none)
      (digestSelection (logFun ℓ) p F (pk o.1.1.user) o.1.1.message o.1.1.signature.randomizer)

/-- **What a won game implies**, unless a guess at a hidden value was right: the flag is set, a
signed encoding has a collision, or the digest of the forgery is covered. -/
def Event (Snd : F.Sound)
    (w : (Option ((Fin N → PublicKey) × Outcome p F N) × State Bytes HashOutput) ×
      HState ((hypertree hp S).Coord N) ((hypertree hp S).Val N) Bytes HashOutput) : Prop :=
  w.1.2.flag = true ∨ EncColl w.2.known w.2.base ∨
    ∃ pk o, w.1.1 = some (pk, o) ∧ Covered Snd pk o w.1.2.log

open Classical in
noncomputable instance (Snd : F.Sound) :
    DecidablePred (Event (hp := hp) (S := S) (N := N) Snd) :=
  fun _ => Classical.propDecidable _

end Sphincs.LeanSphincs
