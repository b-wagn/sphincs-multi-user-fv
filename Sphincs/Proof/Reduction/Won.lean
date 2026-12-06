import Sphincs.Proof.Reduction.Invariant

/-!
# A won game ends in the event

The game with the keys of a table, under the simulator with the table: if it is won, a guess at
a hidden value was right or the game ends in `Event` (`tableWon_event`). So the game of `N` keys
is won at most as often as a uniform table is not good or has an encoding of a user that is the
first valid encoding of another user with the same parameter (`NoEncClash`), or the game with
revealed keys under the lazy table ends in `Event` or pays for its guesses
(`average_seededGame_le_event`).

Two users may have the same parameter. A hash input of the verification of a forgery is then
the input of a node of the user of the forgery or of another user with this parameter
(`node_or_fresh`). In a good table these users have different labels at every node that is not
an encoding, so a collision with a hash of the key and a hit of a surrogate show as for one
user; an encoding of the other user that collides with a signed one is excluded by
`NoEncClash`.

At the end of a game, take the hash function that answers the nodes by their labels and every
other input as the simulator did. Under it the answers of the game are the signatures of the
scheme, and the forgery verifies. So it breaks a hash of the key or its digest is covered
(`forgery_breaks_or_covered`), and each way of breaking a hash shows in the state of the
simulator:

* a collision with a hash of the key, or a hit of a surrogate: the answer of the random oracle
  met a target, or the input is the input of a node with a hidden part;
* a hidden input: the simulator answered a node with a hidden part;
* a collision with a signed encoding: `EncColl`.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser Sphincs.Cover

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {Snd : F.Sound} {N : ℕ} {hG : S.Guards hF Snd}
  {T : (hypertree hp S).Table N}

/-! ## Answered inputs -/

/-- An answered input under the parameter of a user, at an address that fits: unless a guess at
a hidden value was right, it is the input of a node of a user with this parameter or of no node
at all. -/
theorem node_or_fresh
    {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)} {s : State Bytes HashOutput}
    {hs : HState ((hypertree hp S).Coord N) ((hypertree hp S).Val N) Bytes HashOutput}
    (hsound : Sound (keyGraph hp S N) T (PubT hG T O) s hs) (u : Fin N) {a : Address}
    (ha : a.Fits) {payload : Bytes} {y : HashOutput}
    (hlog : s.log (Hashing.tweakableInput (Layout.param T u) a payload) = some y) :
    hs.hit = true ∨
      (∃ (u' : Fin N) (i : Ix p S), Layout.param T u' = Layout.param T u ∧
        ixAddr p S (Layout.param T u) i = a ∧
        payOf (ixAtoms p S (Layout.param T u) i) (Layout.seed T u') (Layout.labs T u') =
          payload ∧
        (hypertree hp S).build N T (Layout.twNode u' i) =
          Hashing.tweakableInput (Layout.param T u) a payload) ∨
      ∀ b, (hypertree hp S).build N T b ≠ Hashing.tweakableInput (Layout.param T u) a payload := by
  by_cases hb : ∃ b, (hypertree hp S).build N T b =
      Hashing.tweakableInput (Layout.param T u) a payload
  · obtain ⟨⟨u', (d | i | m)⟩, hb⟩ := hb
    · have hlen := congrArg List.length hb
      simp only [Layout.build, Hashing.length_seedInput, Hashing.length_tweakableInput] at hlen
      omega
    · obtain ⟨hP, haddr, hpay⟩ :=
        Hashing.tweakableInput_injective ((hypertree hp S).fits _ _) ha hb
      refine Or.inr (Or.inl ⟨u', i, hP, ?_, ?_, hb⟩)
      · rw [← hP]
        exact haddr
      · rw [← hP]
        exact hpay
    · rw [← hb] at hlog
      rcases Builder.public_of_sound ((hypertree hp S).builder N) hsound
        (b := Layout.randNode u' m) hlog with hhit | hpub
      · exact Or.inl hhit
      · have hprf := hpub (Layout.halfC (Layout.prfNode u') 0) (by
          change _ ∈ [_, _, _]
          simp)
        have h10 : (1 : Fin 2) = 0 := hprf
        exact absurd h10 (by decide)
  · exact Or.inr (Or.inr fun b hb' => hb ⟨b, hb'⟩)

theorem Layout.builder_target (L : Layout) (N : ℕ) : (L.builder N).target = L.target N := rfl

/-- The target of a node of a layout for an input under an address that aims at it. -/
theorem Layout.target_eq_some {L : Layout} {N : ℕ} (u : Fin N) (i : L.Idx) (x : Bytes)
    (y : HashOutput)
    (h : ∃ P : Digest, ∃ a : Address, ∃ payload : Bytes,
      a.Fits ∧ payload.length ≠ 36 ∧ payload.length ≠ 45 ∧
        x = Hashing.tweakableInput P a payload ∧ L.aim P a = some i) :
    (L.builder N).target (Layout.twNode u i) x y =
      some [Layout.halfClaim (Layout.paramNode u) 0 h.choose,
        Layout.halfClaim (Layout.twNode u i) 0 (firstHalf y)] := by
  rw [Layout.builder_target]
  unfold Layout.target Layout.twNode
  simp only
  rw [dif_pos h]

/-- The answer to an input of no node has the first half of the label that the layout aims at
under its address: the flag is set. -/
theorem flag_of_aimed {s : State Bytes HashOutput} (hflag : Flagged (keyGraph hp S N) T s)
    (u : Fin N) {a : Address} (ha : a.Fits) {payload : Bytes} {y : HashOutput} {i : Ix p S}
    (hlog : s.log (Hashing.tweakableInput (Layout.param T u) a payload) = some y)
    (hno : ∀ b, (hypertree hp S).build N T b ≠
      Hashing.tweakableInput (Layout.param T u) a payload)
    (h36 : payload.length ≠ 36) (h45 : payload.length ≠ 45)
    (haim : Aimed p S (Layout.param T u) a i)
    (hy : firstHalf y = firstHalf (Layout.labs T u i)) : s.flag = true := by
  have hex : ∃ P : Digest, ∃ a' : Address, ∃ payload' : Bytes,
      a'.Fits ∧ payload'.length ≠ 36 ∧ payload'.length ≠ 45 ∧
        Hashing.tweakableInput (Layout.param T u) a payload =
          Hashing.tweakableInput P a' payload' ∧ (hypertree hp S).aim P a' = some i :=
    ⟨_, a, payload, ha, h36, h45, rfl, aim_eq_some p haim⟩
  have htarget := Layout.target_eq_some (L := hypertree hp S) u i
    (Hashing.tweakableInput (Layout.param T u) a payload) y hex
  refine Builder.flag_of_flagged ((hypertree hp S).builder N) (T := T) hflag hlog hno
    (b := Layout.twNode u i) htarget ?_
  obtain ⟨a', payload', ha', -, -, heq, -⟩ := hex.choose_spec
  have hP := (Hashing.tweakableInput_injective ha ha' heq).1
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hP
  · exact (Layout.firstHalf_lab T _).symm.trans hy.symm

/-! ## The hash function at the end of a game -/

/-- The hash function at the end of a game: the input of every node is answered by its label,
every other input as the simulator answered it. -/
noncomputable def endFun (T : (hypertree hp S).Table N) (s : State Bytes HashOutput) : HashFun :=
  fun x => @dite _ (∃ b, (hypertree hp S).build N T b = x) (Classical.propDecidable _)
    (fun h => Layout.lab T h.choose) fun _ => logFun s.log x

/-- The hash function at the end of a game follows the table and extends the log. -/
theorem compatible_endFun (hT : (hypertree hp S).Good N T) {s : State Bytes HashOutput}
    {hs : HState ((hypertree hp S).Coord N) ((hypertree hp S).Val N) Bytes HashOutput}
    (hc : Consistent (keyGraph hp S N) T s hs) : Compatible T s (endFun T s) := by
  refine ⟨fun b => ?_, fun x y hxy => ?_⟩
  · have h : ∃ b', (hypertree hp S).build N T b' = (hypertree hp S).build N T b := ⟨b, rfl⟩
    unfold endFun
    rw [dif_pos h, Layout.injective_build hT h.choose_spec]
  · unfold endFun
    by_cases h : ∃ b, (hypertree hp S).build N T b = x
    · rw [dif_pos h]
      exact ((hc x y hxy).1 h.choose h.choose_spec).symm
    · rw [dif_neg h]
      exact logFun_of_some hxy

/-! ## The messages of a user -/

/-- The messages of the signing requests of a user that the game answered. -/
def GameState.messages (g : GameState p F N) (u : Fin N) : List Message :=
  g.signed.filterMap fun entry => if entry.1.user = u then some entry.1.message else none

theorem GameState.mem_messages {g : GameState p F N} {u : Fin N} {message : Message} :
    message ∈ g.messages u ↔ ∃ entry ∈ g.signed, entry.1 = ⟨u, message⟩ := by
  unfold GameState.messages
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨eu, em⟩, answer⟩, hentry, h⟩
    dsimp only at h
    split at h
    · rename_i hu
      obtain rfl := Option.some.inj h
      subst hu
      exact ⟨_, hentry, rfl⟩
    · exact absurd h (by simp)
  · rintro ⟨entry, hentry, h⟩
    exact ⟨entry, hentry, by rw [h]; simp⟩

variable {g : GameState p F N} {z : SimState hp S N} {H : HashFun}

/-- Every opened selection is that of the digest of a signature of a message of the user. -/
theorem EInv.signedDigest_of_opened (h : EInv hG T (g, z)) (hH : Compatible T z.1 H) {u : Fin N}
    {index : Fin (2 ^ p.totalHeight)} {selected : F.Selection}
    (hO : (u, index, selected) ∈ g.opened) :
    ∃ message ∈ g.messages u,
      signedDigest H p F (tableSecretKey T u) message = some (index.val, selected) := by
  obtain ⟨⟨⟨eu, em⟩, answer⟩, hentry, huser, sig, hsig, hidx, hsel⟩ :=
    h.signed_of_opened H hH (u, index, selected) hO
  dsimp only at huser hsig hidx hsel
  subst huser
  have hsigned := h.signed H hH _ hentry
  dsimp only at hsigned
  refine ⟨em, GameState.mem_messages.mpr ⟨_, hentry, rfl⟩, ?_⟩
  unfold signedDigest
  rw [← hsigned, hsig]
  exact congrArg some (Prod.ext hidx hsel)

/-- The selection of the digest of every signature of a message of the user is opened. -/
theorem EInv.opened_of_signedDigest (h : EInv hG T (g, z)) (hH : Compatible T z.1 H) {u : Fin N}
    {message : Message} (hm : message ∈ g.messages u) {d : ℕ × F.Selection}
    (hd : signedDigest H p F (tableSecretKey T u) message = some d) :
    ∃ hlt : d.1 < 2 ^ p.totalHeight, (u, ⟨d.1, hlt⟩, d.2) ∈ g.opened := by
  obtain ⟨entry, hentry, hreq⟩ := GameState.mem_messages.mp hm
  have hsigned := h.signed H hH entry hentry
  rw [hreq] at hsigned
  unfold signedDigest at hd
  obtain ⟨sig, hsig, rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨⟨eu, eidx, esel⟩, he, huser, hidx, hsel⟩ :=
    h.opened_of_signed H hH entry hentry sig (hsigned.trans hsig)
  rw [hreq] at huser hidx hsel
  dsimp only at huser hidx hsel
  subst huser
  have hlt : digestIndex H p F (tablePublicKey T eu) message sig.randomizer <
      2 ^ p.totalHeight := hidx ▸ eidx.isLt
  refine ⟨hlt, ?_⟩
  have h1 : eidx = ⟨digestIndex H p F (tablePublicKey T eu) message sig.randomizer, hlt⟩ :=
    Fin.ext hidx
  rw [h1, hsel] at he
  exact he

/-! ## The ways to break a hash -/

variable {inputs : List Bytes}

/-- **A collision with a hash of the key**: a guess at a hidden value was right, or the flag is
set. -/
theorem flag_of_collision (hT : (hypertree hp S).Good N T) (h : EInv hG T (g, z))
    (hH : Compatible T z.1 H) (u : Fin N) (hin : ∀ x ∈ inputs, z.1.log x = some (H x))
    {address : Address} {forged honest : Bytes}
    (hcol : Collision H (Layout.param T u) inputs address forged honest)
    (hhashed : Hashed H p F Snd (tableSecretKey T u) address honest) :
    z.2.hit = true ∨ z.1.flag = true := by
  have hKL := keyLabelled_of_follows hH.1 u
  obtain ⟨i, rfl, rfl, haim⟩ := hashed_node hp hG hKL (tableSecretKey T u) rfl rfl hhashed
  have hlog := hin _ hcol.mem
  rcases node_or_fresh h.inv.sound u (ixAddr_fits hp S _ i) hlog with
    hhit | ⟨u', i', hP', haddr, hpay, hbuild⟩ | hno
  · exact Or.inl hhit
  · exfalso
    have hii : i' = i ∨ ∃ key c c', i' = .inl (.enc key c) ∧ i = .inl (.enc key c') := by
      rcases i' with b' | i' <;> rcases i with b | i
      · rcases HNode.eq_of_addr_eq haddr with rfl | ⟨key, c, c', rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨key, c, c', rfl, rfl⟩
      · exact absurd haddr (HNode.addr_ne p _ b' i)
      · exact absurd haddr.symm (HNode.addr_ne p _ b i')
      · exact Or.inl (congrArg Sum.inr (S.addr_injective haddr))
    rcases hii with rfl | ⟨key, c, c', rfl, rfl⟩
    · by_cases hu : u' = u
      · obtain rfl := hu.symm
        exact hcol.ne hpay.symm
      · -- the node of another user with the same parameter: their labels differ
        have henc : isEnc p S i' = false := by
          rcases i' with b | i'
          · cases b with
            | enc key c =>
              rcases haim with ⟨-, hc⟩ | ⟨height, hb, -⟩
              · exact absurd hc id
              · cases hb
            | _ => rfl
          · rfl
        have h1 := hH.1 (Layout.twNode u' i')
        rw [hbuild] at h1
        have h2 := hcol.eq.trans (congrArg firstHalf (hKL i'))
        have h3 := (congrArg firstHalf h1).symm.trans h2
        rw [Layout.firstHalf_lab] at h3
        exact (hT.2 u' u hu hP').2 (i', 0) (mem_sepSet henc)
          (h3.trans (Layout.firstHalf_lab T _))
    · rcases haim with ⟨-, hc⟩ | ⟨height, hb, -⟩
      · exact hc
      · cases hb
  · refine Or.inr (flag_of_aimed h.inv.flagged u (ixAddr_fits hp S _ i) hlog hno ?_ ?_ haim ?_)
    · rw [hcol.len]
      exact fun hl => (ixAtoms_length_ne p S _ i).1 ((length_payOf _ _ _).symm.trans hl)
    · rw [hcol.len]
      exact fun hl => (ixAtoms_length_ne p S _ i).2 ((length_payOf _ _ _).symm.trans hl)
    · exact hcol.eq.trans (congrArg firstHalf (hKL i))

/-- **A hit of a surrogate**: a guess at a hidden value was right, or the flag is set. -/
theorem flag_of_surrogate (h : EInv hG T (g, z))
    (hH : Compatible T z.1 H) (u : Fin N) (hin : ∀ x ∈ inputs, z.1.log x = some (H x))
    (hsur : SurrogateHit H p (Layout.param T u) (Layout.seed T u) inputs) :
    z.2.hit = true ∨ z.1.flag = true := by
  have hKL := keyLabelled_of_follows hH.1 u
  obtain ⟨a, payload, height, ha, hoff, hlen, hmem, heq⟩ := surrogateHit_node hp hKL hsur
  have hlog := hin _ hmem
  rcases node_or_fresh h.inv.sound u ha hlog with
    hhit | ⟨u', i', hP', haddr, hpay, hbuild⟩ | hno
  · exact Or.inl hhit
  · obtain ⟨atom, hatom, hpub⟩ := offSpine_not_pub (lab := Layout.labs T u') hp hG
      (Ou := openedOf g.opened u') (fun index selected hO => h.landed (u', index, selected) hO)
      (hP'.symm ▸ hoff) i' (by rw [hP']; exact haddr)
    rw [← hbuild] at hlog
    exact Or.inl (hit_of_logged hG h.inv.sound hlog hatom hpub)
  · have hchains : p.chains * 16 ≠ 36 ∧ p.chains * 16 ≠ 45 := ⟨by omega, by omega⟩
    refine Or.inr (flag_of_aimed h.inv.flagged u ha hlog hno ?_ ?_
      (i := .inl (.sur height)) (Or.inr ⟨height, rfl, hoff⟩) heq)
    · rcases hlen with hl | hl <;> rw [hl] <;> omega
    · rcases hlen with hl | hl <;> rw [hl] <;> omega

/-- **A hidden input**: a guess at a hidden value was right. -/
theorem hit_of_hidden (h : EInv hG T (g, z)) (hH : Compatible T z.1 H) (u : Fin N)
    (hin : ∀ x ∈ inputs, z.1.log x = some (H x)) {address : Address} {payload : Bytes}
    (hhidden : Hidden H p F Snd (tableSecretKey T u) (g.messages u) address payload)
    (hmem : Hashing.tweakableInput (Layout.param T u) address payload ∈ inputs) :
    z.2.hit = true := by
  have hKL := keyLabelled_of_follows hH.1 u
  obtain ⟨i, rfl, rfl, atom, hatom, hpub⟩ := hidden_node (Ou := openedOf g.opened u) hp hG hKL
    (tableSecretKey T u) rfl rfl (fun index selected hO => h.signedDigest_of_opened hH hO) hhidden
  exact hit_of_logged hG h.inv.sound (hin _ hmem) hatom hpub

/-- **A collision with a signed encoding**: a guess at a hidden value was right, or the first
valid encoding of a key has a collision. -/
theorem encColl_of_collision (hE : NoEncClash T) (h : EInv hG T (g, z))
    (hH : Compatible T z.1 H) (u : Fin N) (hin : ∀ x ∈ inputs, z.1.log x = some (H x))
    (henc : EncodingCollision H p F (tableSecretKey T u) (g.messages u) inputs) :
    z.2.hit = true ∨ EncColl z.2.known z.2.base := by
  have hKL := keyLabelled_of_follows hH.1 u
  obtain ⟨message, hm, d, hd, hlt, j, counter, digit, forged, hsearch, hlen, hne, hmem, heq⟩ :=
    encodingCollision_node hp hF hKL (tableSecretKey T u) rfl rfl henc
  obtain ⟨hlt', hO⟩ := h.opened_of_signedDigest hH hm hd
  have hsearched := h.searched (u, ⟨d.1, hlt'⟩, d.2) hO j counter digit hsearch
  dsimp only at hsearched
  have hlog := hin _ hmem
  generalize keyOn d.1 hlt j = key at hsearch hne hmem heq hsearched hlog
  -- the first valid encoding of the key
  obtain ⟨k0, -, hk0, rfl, hvalid, hbelow⟩ := encSearch_spec _ _ _ hsearch
  have hk0' : (BitVec.ofNat 32 k0).toNat = k0 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa [WotsC.counterLimit] using hk0)
  have hknown : ∀ k ≤ k0, z.2.known (encC u key (BitVec.ofNat 32 k)) =
      some (T (encC u key (BitVec.ofNat 32 k))) := by
    intro k hk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsearched k (by rw [hk0']; exact hk))
    rw [hv, h.knownT _ v hv]
  have hfirst : FirstValid z.2.known u key (BitVec.ofNat 32 k0)
      (T (encC u key (BitVec.ofNat 32 k0))) := by
    refine ⟨hknown k0 le_rfl, ?_, fun k hk => ⟨_, hknown k (by omega), ?_⟩⟩
    · rw [validDigits_enc, hvalid]
      rfl
    · rw [validDigits_enc]
      exact hbelow k (Nat.zero_le _) (by rwa [hk0'] at hk)
  have hd0 : firstHalf (H (Hashing.tweakableInput (Layout.param T u)
      (ixAddr p S (Layout.param T u) (.inl (.enc key (BitVec.ofNat 32 k0)))) forged)) =
      T (encC u key (BitVec.ofNat 32 k0)) := heq.trans (Layout.firstHalf_lab T _)
  have hfirstT : FirstValidT T u key (BitVec.ofNat 32 k0) := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [validDigits_enc, hvalid]
      rfl
    · rw [validDigits_enc]
      exact hbelow k (Nat.zero_le _) (by rwa [hk0'] at hk)
  rcases node_or_fresh h.inv.sound u (ixAddr_fits hp S _ _) hlog with
    hhit | ⟨u', i', hP', haddr, hpay, hbuild⟩ | hno
  · exact Or.inl hhit
  · by_cases hu : u' = u
    swap
    · -- an encoding of the key of another user with the same parameter
      exfalso
      rcases i' with b' | i'
      swap
      · exact absurd haddr.symm
          (HNode.addr_ne p (Layout.param T u) (.enc key (BitVec.ofNat 32 k0)) i')
      have haddr' : b'.addr (Layout.param T u) =
          (HNode.enc key (BitVec.ofNat 32 k0)).addr (Layout.param T u) := haddr
      obtain ⟨c, rfl⟩ : ∃ c, b' = .enc key c := by
        rcases HNode.eq_of_addr_eq haddr' with rfl | ⟨key', c, c', rfl, hc'⟩
        · exact ⟨_, rfl⟩
        · injection hc' with h1 h2
          exact ⟨c, by rw [h1]⟩
      have h1 := hH.1 (Layout.twNode u' (.inl (.enc key c)))
      rw [hbuild] at h1
      exact hE u u' (Ne.symm hu) hP'.symm key (BitVec.ofNat 32 k0) c hfirstT
        (((Layout.firstHalf_lab T _).symm.trans (congrArg firstHalf h1.symm)).trans hd0)
    obtain rfl := hu.symm
    -- the encoding of the key with another counter
    rcases i' with b' | i'
    swap
    · exact absurd haddr.symm
        (HNode.addr_ne p (Layout.param T u) (.enc key (BitVec.ofNat 32 k0)) i')
    have haddr' : b'.addr (Layout.param T u) =
        (HNode.enc key (BitVec.ofNat 32 k0)).addr (Layout.param T u) := haddr
    rcases HNode.eq_of_addr_eq haddr' with rfl | ⟨key', c, c', rfl, hc'⟩
    · exact absurd hpay.symm hne
    · obtain ⟨rfl, rfl⟩ : key = key' ∧ BitVec.ofNat 32 k0 = c' := by
        injection hc' with h1 h2
        exact ⟨h1, h2⟩
      have hcne : c ≠ BitVec.ofNat 32 k0 := fun hcc => hne (by rw [← hpay, hcc])
      refine Or.inr ⟨u, key, _, _, hfirst, Or.inl ⟨c, hcne, ?_⟩⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.revealed _ _ hlog
        (Layout.twNode u (.inl (.enc key c))) hbuild (encC u key c) (by
          change _ ∈ [_, _]
          simp))
      rw [hv, h.knownT _ v hv]
      have h1 := hH.1 (Layout.twNode u (.inl (.enc key c)))
      rw [hbuild] at h1
      exact congrArg some (((Layout.firstHalf_lab T _).symm.trans
        (congrArg firstHalf h1.symm)).trans hd0)
  · -- an answer of the random oracle
    refine Or.inr ⟨u, key, _, _, hfirst, Or.inr ⟨Layout.param T u, forged, H _, hlen, ?_,
      (h.inv.consistent _ _ hlog).2 (fun ⟨b, hb⟩ => hno b hb), hd0⟩⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.params u)
    rw [hv, h.knownT _ v hv]
    rfl

/-! ## A forgery at the end of a game -/

/-- **The digest of the forgery is covered**, in the words of the event. -/
theorem EInv.covered (h : EInv hG T (g, z)) (hH : Compatible T z.1 H)
    (forgery : Forgery Message (Signature p F) N)
    (hlogged : ∀ input ∈ log H (MessageDigest.digest p F (tablePublicKey T forgery.user)
      forgery.message forgery.signature.randomizer), (z.1.log input).isSome = true)
    (hnew : ¬ (forgery.message ∈ g.messages forgery.user ∧ ∃ honest,
      eval H (sign p F (tableSecretKey T forgery.user) forgery.message) = some honest ∧
        honest.randomizer = forgery.signature.randomizer))
    (hcov : Snd.Covers
      (openedAt H p F (tableSecretKey T forgery.user) (g.messages forgery.user)
        (digestIndex H p F (tablePublicKey T forgery.user) forgery.message
          forgery.signature.randomizer))
      (digestSelection H p F (tablePublicKey T forgery.user) forgery.message
        forgery.signature.randomizer)) :
    Covered Snd (fun u => tablePublicKey T u) ((forgery, true), g) z.1.log := by
  have hagree : ∀ input ∈ log H (MessageDigest.digest p F (tablePublicKey T forgery.user)
      forgery.message forgery.signature.randomizer), logFun z.1.log input = H input := by
    intro input hmem
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hlogged input hmem)
    rw [logFun_of_some hy, hH.2 input y hy]
  obtain ⟨hev, hlg⟩ := Agrees.congr (MessageDigest.agrees_digest p F
    (tablePublicKey T forgery.user) forgery.message forgery.signature.randomizer) hagree
  have hidx : digestIndex (logFun z.1.log) p F (tablePublicKey T forgery.user) forgery.message
      forgery.signature.randomizer = digestIndex H p F (tablePublicKey T forgery.user)
        forgery.message forgery.signature.randomizer := congrArg (MessageDigest.index p) hev
  have hsel : digestSelection (logFun z.1.log) p F (tablePublicKey T forgery.user)
      forgery.message forgery.signature.randomizer = digestSelection H p F
        (tablePublicKey T forgery.user) forgery.message forgery.signature.randomizer :=
    congrArg (MessageDigest.selection p F) hev
  refine ⟨fun input hmem => hlogged input (hlg ▸ hmem), ?_, ?_⟩
  · rintro ⟨entry, hentry, hreq, sig, hsig, hR⟩
    refine hnew ⟨GameState.mem_messages.mpr ⟨entry, hentry, hreq⟩, sig, ?_, hR⟩
    have hsigned := h.signed H hH entry hentry
    rw [hreq] at hsigned
    exact hsigned.symm.trans hsig
  · change Snd.Covers (g.opened.filterMap fun e =>
        if e.1 = forgery.user ∧ e.2.1.val = digestIndex (logFun z.1.log) p F
          (tablePublicKey T forgery.user) forgery.message forgery.signature.randomizer
        then some e.2.2 else none)
      (digestSelection (logFun z.1.log) p F (tablePublicKey T forgery.user) forgery.message
        forgery.signature.randomizer)
    rw [hidx, hsel]
    refine hG.covers_mono _ _ _ (fun s hs => ?_) hcov
    obtain ⟨message, hm, hs⟩ := List.mem_filterMap.mp hs
    obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hlt, hO⟩ := h.opened_of_signedDigest hH hm hd
    refine List.mem_filterMap.mpr ⟨_, hO, ?_⟩
    split at hs
    · rename_i hdi
      rw [if_pos ⟨rfl, hdi⟩]
      exact hs
    · exact absurd hs (by simp)

/-- **A forgery at the end of a game.** The forgery verifies under every hash function that
extends the log, with logged inputs only, and it is not an answer of the game to its request.
Then a guess at a hidden value was right, or the flag is set, or a signed encoding has a
collision, or the digest of the forgery is covered. -/
theorem EInv.event_of_forgery (hT : (hypertree hp S).Good N T) (hE : NoEncClash T)
    (h : EInv hG T (g, z))
    (forgery : Forgery Message (Signature p F) N)
    (hverify : ∀ H : HashFun, (∀ x y, z.1.log x = some y → H x = y) →
      eval H (verify p F (tablePublicKey T forgery.user) forgery.message forgery.signature) =
          true ∧
        ∀ input ∈ log H (verify p F (tablePublicKey T forgery.user) forgery.message
          forgery.signature), (z.1.log input).isSome = true)
    (hfresh : ¬ ∃ entry ∈ g.signed, entry.1 = forgery.request ∧
      entry.2 = some forgery.signature) :
    z.2.hit = true ∨ z.1.flag = true ∨ EncColl z.2.known z.2.base ∨
      Covered Snd (fun u => tablePublicKey T u) ((forgery, true), g) z.1.log := by
  have hH : Compatible T z.1 (endFun T z.1) := compatible_endFun hT h.inv.consistent
  generalize endFun T z.1 = H at hH
  obtain ⟨hv, hlogged⟩ := hverify H hH.2
  have hKL := keyLabelled_of_follows hH.1 forgery.user
  have hroot : (tableSecretKey T forgery.user).publicKey.root =
      eval H (Merkle.topRoot p (tableSecretKey T forgery.user).publicKey.parameter
        (tableSecretKey T forgery.user).seed) := (reads_topRoot hp hKL).1.symm
  have hin : ∀ x ∈ log H (verify p F (tablePublicKey T forgery.user) forgery.message
      forgery.signature), z.1.log x = some (H x) := by
    intro x hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hlogged x hx)
    rw [hy, hH.2 x y hy]
  have hfresh' : ¬ (forgery.message ∈ g.messages forgery.user ∧
      eval H (sign p F (tableSecretKey T forgery.user) forgery.message) =
        some forgery.signature) := by
    rintro ⟨hm, hs⟩
    obtain ⟨entry, hentry, hreq⟩ := GameState.mem_messages.mp hm
    refine hfresh ⟨entry, hentry, hreq, ?_⟩
    have hsigned := h.signed H hH entry hentry
    rw [hreq] at hsigned
    exact hsigned.trans hs
  rcases forgery_breaks_or_covered H p F hp Snd (tableSecretKey T forgery.user) hroot
      (g.messages forgery.user) forgery.message forgery.signature hv hfresh'
      (fun _ _ _ _ => hG.recovered_length H _ _ _ _ _) with
    hbreak | ⟨hnew, hcov⟩
  · rcases hbreak with ⟨address, forged, honest, hcol, hhashed⟩ | hsur |
      ⟨address, payload, hhidden, hmem⟩ | henc
    · rcases flag_of_collision hT h hH forgery.user hin hcol hhashed with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · rcases flag_of_surrogate h hH forgery.user hin hsur with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inl (hit_of_hidden h hH forgery.user hin hhidden hmem)
    · rcases encColl_of_collision hE h hH forgery.user hin henc with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h1))
  · refine Or.inr (Or.inr (Or.inr (h.covered hH forgery (fun input hmem => ?_) hnew hcov)))
    refine hlogged input ?_
    unfold verify
    rw [log_bind]
    exact List.mem_append_left _ hmem

/-! ## The game of a table -/

/-- The invariant holds once the public keys are revealed. -/
theorem einv_start :
    EInv hG T (({} : GameState p F N), ((State.init : State Bytes HashOutput),
      revealAllT T (List.ofFn fun u => pkCoords T u).flatten (Hidden.State.init ∅))) := by
  have hknown : KnownT T (Hidden.State.init (κ := (hypertree hp S).Coord N)
      (R := (hypertree hp S).Val N) (∅ : Eager.Cache Bytes HashOutput)).known :=
    fun c v hcv => absurd hcv (by simp [Hidden.State.init])
  have hpk := RevealsT.sequenceFin N fun u => revealsT_revealPublicKey (T := T) u
  refine
    { inv := RevealsT.inv (Pub := PubT hG T []) hpk (fun c hc => ?_)
        (inv_init (keyGraph hp S N) T (PubT hG T []) ∅)
      knownT := knownT_revealAllT hknown
      revealed := revealed_init _ _ _
      params := fun u => ?_
      landed := fun e he => absurd he List.not_mem_nil
      searched := fun e he => absurd he List.not_mem_nil
      signed := fun H _ entry he => absurd he List.not_mem_nil
      opened_of_signed := fun H _ entry he => absurd he List.not_mem_nil
      signed_of_opened := fun H _ e he => absurd he List.not_mem_nil }
  · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hcs
    exact pub_pkCoords hG hp u c hc
  · refine Option.isSome_iff_exists.mpr ⟨_, revealAllT_known_of_mem hknown
      (List.mem_flatten.mpr ⟨pkCoords T u, List.mem_ofFn.mpr ⟨u, rfl⟩, ?_⟩)⟩
    unfold pkCoords
    simp

/-- **What the game of a table returns.** Under the simulator with a good table, the game
returns the public keys of the table and an
outcome, the invariant holds at the end, and unless a budget was exceeded the game verified the
forgery as every hash function that extends the log does, with logged inputs only. -/
theorem tableGame_support (hA : F.Agrees) (hG : S.Guards hF Snd)
    (hT : (hypertree hp S).Good N T) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    {w : Option ((Fin N → PublicKey) × Outcome p F N) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (tableSim (keyGraph hp S N) T)
      (tableGame hF qH r adversary)).run (State.init, Hidden.State.init ∅))) :
    ∃ forgery verified g,
      w.1 = some (fun u => tablePublicKey T u, ((forgery, verified), g)) ∧
      EInv hG T (g, w.2) ∧
      (g.over = false → ∀ H : HashFun, (∀ x y, w.2.1.log x = some y → H x = y) →
        verified = eval H (verify p F (tablePublicKey T forgery.user) forgery.message
            forgery.signature) ∧
          ∀ input ∈ log H (verify p F (tablePublicKey T forgery.user) forgery.message
            forgery.signature), (w.2.1.log input).isSome = true) := by
  have hinj : Function.Injective fun u => tablePublicKey T u := injective_tablePublicKey hT
  have hpk := (RevealsT.sequenceFin N fun u => revealsT_revealPublicKey (T := T) u)
    (State.init, Hidden.State.init ∅)
  unfold tableGame at hw
  rw [simulateQ_bind, StateT.run_bind, hpk, pure_bind] at hw
  dsimp only at hw
  rw [if_pos hinj, simulateQ_map, StateT.run_map, support_map, simulateQ_gameSim] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  -- the run of the adversary
  unfold play at hw'
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw'
  obtain ⟨r1, hr1, hw'⟩ := hw'
  rw [simulateQ_stack, support_map] at hr1
  obtain ⟨⟨forgery, g1, z1⟩, hr1, rfl⟩ := hr1
  have h1 : EInv hG T (g1, z1) := OracleComp.simulateQ_run_preservesInv _ _
    (preservesInv_game hT qH r) _ _ einv_start _ hr1
  -- the verification of the forgery
  dsimp only at hw'
  rw [StateT.run_bind] at hw'
  simp only [StateT.run_pure, bind_pure_comp] at hw'
  rw [simulateQ_map, StateT.run_map, simulateQ_stack, Functor.map_map, support_map] at hw'
  obtain ⟨⟨verified, g2, z2⟩, hr2, rfl⟩ := hw'
  obtain ⟨h2, -, hok⟩ := Agrees.trace
    (agrees_verify p hA (tablePublicKey T forgery.user) forgery.message forgery.signature)
    (stack (worldHandler (p := p) (F := F) (N := N) qH) (gameSim hF T)) (EInv hG T)
    (fun σ => σ.2.1.log) (fun σ => σ.1.over = false)
    (fun input σ hσ out hout => EInv.worldHash hT qH hσ input hout) h1 hr2
  exact ⟨forgery, verified, g2, rfl, h2, fun hover => (hok hover).2⟩

/-- **A won game ends in the event.** The game with the keys of a table, under the simulator
with the table: if it is won, a guess at a hidden value was right or the game ends in the
event. -/
theorem tableWon_event (hA : F.Agrees) (hG : S.Guards hF Snd) (hT : (hypertree hp S).Good N T)
    (hE : NoEncClash T) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    {w : Option ((Fin N → PublicKey) × Outcome p F N) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (tableSim (keyGraph hp S N) T)
      (tableGame hF qH r adversary)).run (State.init, Hidden.State.init ∅)))
    (hwon : TableWon w.1) : w.2.2.hit = true ∨ Event Snd ((w.1, w.2.1), w.2.2) := by
  obtain ⟨forgery, verified, g, hw1, hinv, hver⟩ := tableGame_support hA hG hT qH r adversary hw
  obtain ⟨o, ho, hverified, hover, hfresh⟩ := hwon
  rw [hw1] at ho
  obtain rfl := Option.some.inj ho
  dsimp only at hverified hover hfresh
  subst hverified
  rcases hinv.event_of_forgery hT hE forgery
      (fun H hH => ⟨((hver hover H hH).1).symm, (hver hover H hH).2⟩) hfresh with
    h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, hw1, h1⟩))

/-- **The game of `N` keys, by the event.** From uniform seeds and under the random oracle, the
game is won at most as often as: a uniform table is not good or has an encoding of a user that
is the first valid encoding of another user with the same parameter; or the game with revealed
keys, under the lazy table, ends in the event or pays for its guesses. -/
theorem average_seededGame_le_event (hA : F.Agrees) (hF : S.Describes F) (hG : S.Guards hF Snd)
    (qH r : ℕ) (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N) :
    average (fun seeds : Fin N → Seed =>
        Pr[fun z => Won z.1 | (simulateQ (impl Bytes HashOutput)
          (seededGame hp qH r adversary seeds)).run ∅]) ≤
      average (fun T : (hypertree hp S).Table N => open Classical in
          if (hypertree hp S).Good N T ∧ NoEncClash T then (0 : ℝ≥0∞) else 1) +
        expectedValue ((simulateQ (lazySim ((hypertree hp S).builder N).graph)
            (tableGame hF qH r adversary)).run (State.init, Hidden.State.init ∅))
          (fun w => (if Event Snd ((w.1, w.2.1), w.2.2) then 1 else 0) + w.2.2.cost) := by
  classical
  exact average_seededGame_le hA hF qH r adversary NoEncClash (Event Snd) fun _ hT hE _ hw hwon =>
    tableWon_event hA hG hT hE qH r adversary hw hwon

end Sphincs.LeanSphincs
