import Sphincs.Proof.Reduction.CoverBound
import Sphincs.Proof.Reduction.EncClash
import Sphincs.Proof.Simulator.RevealLaw

/-!
# The bound of the game of `N` keys

The game with revealed keys, under the lazy table, ends in the event or pays for its guesses
with probability at most (`expectedValue_event_cost_le`)

* `qH · coverMax + qH · 2 / 2^128`: the digest of the forgery is covered;
* `qH / 2^128`: an answer of the random oracle met a target (the flag);
* `qH / 2^128`: a signed encoding has a collision;
* `qH · (2N / 2^256 + 2 / 2^128)`: the cost of the guesses at hidden values;
* `N (N - 1) / 2 · 4 qH / 2^256`: two users have the same parameter, so that a hash call can
  meet a hash of both.

The last three bounds are per user with the parameter of the input (`sharing`), and the keys
that are revealed have the parameters of a uniform table (`expectedValue_sharedPairs_le`).

With the tables that are not good, in which two users share a seed, or share a parameter and a
half of a label, or in which an encoding of a user is the first valid encoding of another user
with the same parameter, this bounds the game of `N` keys from uniform seeds under the random
oracle (`average_seededGame_le_bound`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser Sphincs.Cover

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} [Fintype F.Selection] {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}

/-- An event that implies one of three others holds at most as often as they do. -/
theorem indicator_le_three (A B C E : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable E] (h : E → B ∨ C ∨ A) :
    (if E then (1 : ℝ≥0∞) else 0) ≤
      (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) := by
  by_cases hE : E
  · rw [if_pos hE]
    rcases h hE with hb | hc | ha
    · rw [if_pos hb]
      exact le_trans le_add_self le_self_add
    · rw [if_pos hc]
      exact le_add_self
    · rw [if_pos ha]
      exact le_trans le_self_add le_self_add
  · rw [if_neg hE]
    exact bot_le

omit [Fintype F.Selection] in
/-- **Once the public keys are revealed**: the random oracle was not asked, no guess was made,
and no walk of randomizers is revealed. -/
theorem start_of_mem_publicKeys {w : (Fin N → PublicKey) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (sequenceFin N fun u => revealPublicKey u)).run
        ((State.init : State Bytes HashOutput), Hidden.State.init ∅))) :
    w.2.1 = (State.init : State Bytes HashOutput) ∧ w.2.2.cost = 0 ∧
      ∀ (u : Fin N) (m : Message) (h : Fin 2),
        w.2.2.known (Layout.halfC (Layout.randNode u m) h) = none := by
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hw₁ := of_mem_lazy_publicKeys hw hT₁
  have hst : w.2.2 = revealAllT T₁ (List.ofFn fun u => pkCoords T₁ u).flatten
      (Hidden.State.init ∅) := congrArg (fun a => a.2.2) hw₁
  refine ⟨congrArg (fun a => a.2.1) hw₁, ?_, fun u m h => ?_⟩
  · rw [hst, revealAllT_cost]
    rfl
  · rw [hst, revealAllT_known_of_not_mem]
    · rfl
    · intro hmem
      obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hmem
      obtain ⟨u', rfl⟩ := List.mem_ofFn.mp hcs
      unfold pkCoords at hc
      rw [List.append_nil, List.mem_append, List.mem_singleton] at hc
      rcases hc with h' | h'
      · cases (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h')).1).2
      · obtain ⟨i, h'', e⟩ := tw_of_mem_atomCoords h'
        exact rand_ne_tw _ _ _ _ _ _ e

omit [Fintype F.Selection] in
/-- **The revealed keys have the parameters of a uniform table**: the expected number of pairs
of users with the same parameter is at most `N (N - 1) / 2 / 2^128`. -/
theorem expectedValue_sharedPairs_le :
    expectedValue ((simulateQ (lazySim (keyGraph hp S N))
        (sequenceFin N fun u => revealPublicKey u)).run
          ((State.init : State Bytes HashOutput), Hidden.State.init ∅))
      (fun a => (sharedPairs a.1 : ℝ≥0∞)) ≤ (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 128) := by
  simp only [sharedPairs_cast]
  rw [expectedValue_finsetSum]
  simp only [expectedValue_finsetSum]
  rw [← sum_lt_const N]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  by_cases huv : u < v
  · rw [if_pos huv]
    refine (expectedValue_lazySim_le_average (keyGraph hp S N) _
      (fun T u => tablePublicKey T u) (fun T => (List.ofFn fun u => pkCoords T u).flatten)
      (fun T => RevealsT.sequenceFin N fun u => revealsT_revealPublicKey u)
      (fun w hw => (start_of_mem_publicKeys hw).2.1)
      (fun pk => u < v ∧ (pk u).parameter = (pk v).parameter)).trans (le_of_eq ?_)
    simp only [huv, true_and]
    exact Layout.average_param_eq _ N (ne_of_lt huv)
  · rw [if_neg huv]
    exact expectedValue_le_of_le _ fun a => by rw [if_neg fun h => huv h.1]

/-- **The game with revealed keys, under the lazy table**: it ends in the event or pays for its
guesses with probability at most the bound of the covered digests, of the flag, of the
collisions with signed encodings and of the cost of the guesses, and what users with the same
parameter add to the last three. -/
theorem expectedValue_event_cost_le (hG : S.Guards hF Snd) (hB : Balanced hp F) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N) :
    expectedValue ((simulateQ (lazySim (keyGraph hp S N))
          (tableGame hF qH r adversary)).run (State.init, Hidden.State.init ∅))
        (fun w => (if Event Snd ((w.1, w.2.1), w.2.2) then 1 else 0) + w.2.2.cost) ≤
      qH * coverMax Snd.Covers p.totalHeight p.keptHeight N r + qH * (2 / 2 ^ 128) +
        qH * (1 / 2 ^ 128) + qH * (1 / 2 ^ 128) + qH * (2 * N / 2 ^ 256 + 2 / 2 ^ 128) +
        (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 128) * (qH * (4 / 2 ^ 128)) := by
  classical
  rw [expectedValue_lazy_tableGame]
  refine (expectedValue_mono_of_support (h := fun a =>
    (qH * coverMax Snd.Covers p.totalHeight p.keptHeight N r + qH * (2 / 2 ^ 128) +
      qH * (1 / 2 ^ 128) + qH * (1 / 2 ^ 128) + qH * (2 * N / 2 ^ 256 + 2 / 2 ^ 128)) +
      (sharedPairs a.1 : ℝ≥0∞) * (qH * (4 / 2 ^ 128))) fun a ha => ?_).trans ?_
  · obtain ⟨hstate, hcost, hrand⟩ := start_of_mem_publicKeys ha
    obtain ⟨henc, hbase⟩ := enc_none_start ha
    have hflag0 : a.2.1.flag = false := by
      rw [hstate]
      rfl
    by_cases hinj : Function.Injective a.1
    · rw [if_pos hinj]
      have hz : KInv hG a.1 [] a.2 := kinv_start ha hinj
      have hcinv : CInv hG a.1 ({}, a.2) := ⟨hz, fun u m h hc => by
        rw [hrand] at hc
        exact absurd hc (by simp)⟩
      have hlog : ∀ x, a.2.1.log x = none := fun x => by
        rw [hstate]
        rfl
      have h1 := expectedValue_covered_le hB qH r adversary hcinv hlog
      have h2 := expectedValue_flag_le (hG := hG) qH r adversary hz
      have h3 := expectedValue_encColl_le (hG := hG) qH r adversary hz
      have h4 := expectedValue_cost_le (hG := hG) qH r adversary hz
      rw [hflag0, if_neg Bool.false_ne_true, zero_add] at h2
      rw [encPot_eq_zero a.1 henc hbase, zero_add] at h3
      rw [hcost, zero_add] at h4
      refine (expectedValue_mono _ (h := fun b : Outcome p F N × SimState hp S N =>
        (if Covered Snd a.1 b.1 b.2.1.log then (1 : ℝ≥0∞) else 0) +
          (if b.2.1.flag = true then 1 else 0) +
          (if EncColl b.2.2.known b.2.2.base then 1 else 0) + b.2.2.cost) fun b => ?_).trans ?_
      · refine add_le_add (indicator_le_three _ _ _ _ ?_) le_rfl
        rintro (hf | hc | ⟨pk', o', heq, hcov⟩)
        · exact Or.inl hf
        · exact Or.inr (Or.inl hc)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          exact Or.inr (Or.inr hcov)
      · rw [expectedValue_add, expectedValue_add, expectedValue_add]
        refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans (le_of_eq ?_)
        rw [sharing_cast]
        simp only [div_eq_mul_inv]
        ring
    · rw [if_neg hinj, hcost, add_zero, if_neg]
      · exact bot_le
      · rintro (hf | hc | ⟨pk', o', heq, -⟩)
        · rw [hflag0] at hf
          exact absurd hf (by simp)
        · exact not_encColl_of_none henc hc
        · exact absurd heq (by simp)
  · rw [expectedValue_add, expectedValue_mul_const]
    exact add_le_add (expectedValue_le_of_le _ fun _ => le_rfl)
      (mul_le_mul' expectedValue_sharedPairs_le le_rfl)

/-- **The game of `N` keys.** From uniform seeds and under the random oracle, the game with
`qH` hash calls and `r` signatures per user is won with probability at most the bound of the
cover game of the scheme, `qH · coverMax`, and

* `qH · 2 / 2^128`: the randomizers of a signature meet a digest that the adversary asked for;
* `qH · (4 / 2^128 + 2N / 2^256)`: targets, collisions with signed encodings, guesses;
* `N (N - 1) / 2 · 4 qH / 2^256`: the same for a second user with the same parameter;
* `N (N - 1) / 2 · (2 + |sep| + 2 · keys · 2^32) / 2^256`: two users share a seed, or share a
  parameter and a half of a label, or an encoding of the one is the first valid encoding of
  the other. -/
theorem average_seededGame_le_bound (hA : F.Agrees) (hG : S.Guards hF Snd)
    (hB : Balanced hp F) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N) :
    average (fun seeds : Fin N → Seed =>
        Pr[fun z => Won z.1 | (simulateQ (impl Bytes HashOutput)
          (seededGame hp qH r adversary seeds)).run ∅]) ≤
      ((N * (N - 1) / 2 : ℕ) * ((2 + (hypertree hp S).sep.card) / 2 ^ 256) +
        (N * (N - 1) / 2 : ℕ) * (2 * (Fintype.card (KeyAt p) * 2 ^ 32) / 2 ^ 256)) +
        (qH * coverMax Snd.Covers p.totalHeight p.keptHeight N r + qH * (2 / 2 ^ 128) +
          qH * (1 / 2 ^ 128) + qH * (1 / 2 ^ 128) + qH * (2 * N / 2 ^ 256 + 2 / 2 ^ 128) +
          (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 128) * (qH * (4 / 2 ^ 128))) := by
  classical
  refine (average_seededGame_le_event hA hF hG qH r adversary).trans
    (add_le_add ?_ (expectedValue_event_cost_le hG hB qH r adversary))
  refine (average_mono (g := fun T : (hypertree hp S).Table N =>
    (if (hypertree hp S).Good N T then (0 : ℝ≥0∞) else 1) +
      if NoEncClash T then (0 : ℝ≥0∞) else 1) fun T => ?_).trans ?_
  · by_cases hT : (hypertree hp S).Good N T
    · by_cases hE : NoEncClash T
      · rw [if_pos (show (hypertree hp S).Good N T ∧ NoEncClash T from ⟨hT, hE⟩)]
        exact zero_le
      · rw [if_neg hE]
        exact le_trans (by split_ifs <;> simp) le_add_self
    · rw [if_neg hT]
      exact le_trans (by split_ifs <;> simp) le_self_add
  · rw [average_add]
    exact add_le_add (Layout.average_not_good_le _ N) average_not_noEncClash_le

end Sphincs.LeanSphincs
