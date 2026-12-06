import Sphincs.Proof.Soundness.Events
import Sphincs.Proof.Correctness.Scheme

/-!
# A forgery breaks a hash or its digest is covered

Under one hash function, a signature that verifies and that the signer did not return for its
message breaks a hash of the key (`Breaks`), or the digest of its message with its randomizer is
not the digest of a signature and the signatures cover what it selects in its instance.

The proof walks down the layers. The root of a layer is the root of the key's tree, so the path
is the path of the signer and the leaf is the leaf of a WOTS+C key; the signature of that key
then signs what the signer signs, which is the root of the tree below.
-/

namespace Sphincs.LeanSphincs

variable (H : HashFun) (p : Params) (F : FewTime)

/-! ## Folds over the layers -/

/-- A monadic fold over the indices below `n` that keeps an invariant: its value, and what it
hashes at every index. -/
theorem foldlM_finRange_invariant {β : Type} :
    ∀ (n : ℕ) (f : β → Fin n → Det β) (acc : ℕ → β) (init : β), init = acc 0 →
      (∀ j : Fin n, eval H (f (acc j.val) j) = acc (j.val + 1)) →
      eval H ((List.finRange n).foldlM f init) = acc n ∧
        ∀ j : Fin n, log H (f (acc j.val) j) ⊆ log H ((List.finRange n).foldlM f init)
  | 0, _, _, _, h0, _ => by
    refine ⟨?_, fun j => j.elim0⟩
    simp [h0]
  | n + 1, f, acc, init, h0, hstep => by
    obtain ⟨heval, hlog⟩ := foldlM_finRange_invariant n (fun b i => f b i.castSucc) acc init h0
      (fun j => hstep j.castSucc)
    rw [List.finRange_succ_last, List.foldlM_append, List.foldlM_map]
    refine ⟨?_, fun j => ?_⟩
    · rw [eval_bind, heval, List.foldlM_cons, eval_bind, List.foldlM_nil, eval_pure]
      exact hstep (Fin.last n)
    · rw [log_bind, heval]
      by_cases hj : j.val < n
      · exact fun x hx => List.mem_append_left _ (hlog ⟨j.val, hj⟩ hx)
      · obtain rfl : j = Fin.last n := Fin.ext (by
          have := j.isLt
          simp only [Fin.val_last]
          omega)
        intro x hx
        refine List.mem_append_right _ ?_
        rw [List.foldlM_cons, log_bind]
        exact List.mem_append_left _ hx

/-! ## The layers of a signature -/

/-- One layer of the walk of the verifier. -/
def layerStep (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (message : Option Bytes) (j : Fin p.layers) : Det (Option Bytes) := do
  let some message := message | return none
  let some leafValue ← WotsC.leafFromSignature p parameter j.val (treeAt p index j.val)
    (leafAt p index j.val) message (signature.layers j).counter
    (signature.layers j).chainValues | return none
  let root ← Merkle.rootFromPath parameter j.val (treeAt p index j.val) (leafAt p index j.val)
    (signature.layers j).path leafValue
  return some (bytes 16 root)

theorem rootFromLayers_eq (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (instanceKey : Bytes) :
    (rootFromLayers p F parameter index signature instanceKey : Det (Option Bytes)) =
      (List.finRange p.layers).foldlM (layerStep p F parameter index signature)
        (some instanceKey) := rfl

/-- What layer `j` of a signature signs, if the layers below verify. -/
def layerInput (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (instanceKey : Bytes) : ℕ → Option Bytes
  | 0 => some instanceKey
  | j + 1 =>
    if h : j < p.layers then
      eval H (layerStep p F parameter index signature
        (layerInput parameter index signature instanceKey j) ⟨j, h⟩)
    else none

theorem eval_layerStep_none (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (j : Fin p.layers) : eval H (layerStep p F parameter index signature none j) = none := by
  unfold layerStep
  simp only [eval_pure]

theorem eval_layerStep_some (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (j : Fin p.layers) (message : Bytes) :
    eval H (layerStep p F parameter index signature (some message) j) =
      (eval H (WotsC.leafFromSignature p parameter j.val (treeAt p index j.val)
        (leafAt p index j.val) message (signature.layers j).counter
        (signature.layers j).chainValues)).map fun leafValue =>
        bytes 16 (eval H (Merkle.rootFromPath parameter j.val (treeAt p index j.val)
          (leafAt p index j.val) (signature.layers j).path leafValue)) := by
  unfold layerStep
  simp only [eval_bind]
  cases eval H (WotsC.leafFromSignature p parameter j.val (treeAt p index j.val)
      (leafAt p index j.val) message (signature.layers j).counter
      (signature.layers j).chainValues) with
  | none => simp only [eval_pure, Option.map_none]
  | some leafValue => simp only [eval_bind, eval_pure, Option.map_some]

theorem mem_log_layerStep (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (j : Fin p.layers) (message : Bytes) {leafValue : Digest}
    (hleaf : eval H (WotsC.leafFromSignature p parameter j.val (treeAt p index j.val)
      (leafAt p index j.val) message (signature.layers j).counter
      (signature.layers j).chainValues) = some leafValue) (x : Bytes) :
    x ∈ log H (layerStep p F parameter index signature (some message) j) ↔
      x ∈ log H (WotsC.leafFromSignature p parameter j.val (treeAt p index j.val)
        (leafAt p index j.val) message (signature.layers j).counter
        (signature.layers j).chainValues) ∨
      x ∈ log H (Merkle.rootFromPath parameter j.val (treeAt p index j.val)
        (leafAt p index j.val) (signature.layers j).path leafValue) := by
  unfold layerStep
  simp only [log_bind, hleaf, log_pure, List.append_nil, List.mem_append]

/-! ## The paths of two indices -/

/-- The tree of a layer below the top is the leaf of the layer above. -/
theorem treeAt_eq_split (index j : ℕ) (hj : j + 1 ≠ p.layers) :
    treeAt p index j =
      2 ^ p.layerHeight (j + 1) * treeAt p index (j + 1) + leafAt p index (j + 1) := by
  have hb : p.heightBelow j + p.layerHeight j = p.heightBelow (j + 1) := by
    rw [Params.layerHeight, if_neg hj, Params.heightBelow, Params.heightBelow, Nat.mul_succ]
  rw [treeAt, treeAt, leafAt, hb, pow_add, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod _ _).symm

/-- Two indices with the same WOTS+C key at a layer let it sign the same message. -/
theorem layerMessage_congr (sk : SecretKey) {index index' : ℕ} (j : ℕ) (hj : j < p.layers)
    (ht : treeAt p index j = treeAt p index' j) (hl : leafAt p index j = leafAt p index' j) :
    eval H (layerMessage p F sk index j) = eval H (layerMessage p F sk index' j) := by
  cases j with
  | zero =>
    show eval H (F.publicKey _ _ (treeAt p index 0) (leafAt p index 0)) =
      eval H (F.publicKey _ _ (treeAt p index' 0) (leafAt p index' 0))
    rw [ht, hl]
  | succ j =>
    rw [eval_layerMessage_succ, eval_layerMessage_succ, treeAt_eq_split p index j (by omega),
      treeAt_eq_split p index' j (by omega), ht, hl]

/-- What the signature of a message is made of, by its index. -/
theorem signedDigest_eq_some {sk : SecretKey} {message : Message} {d : ℕ × F.Selection}
    (hd : signedDigest H p F sk message = some d) :
    ∃ signature, eval H (sign p F sk message) = some signature ∧
      d.1 = digestIndex H p F sk.publicKey message signature.randomizer ∧
      d.2 = digestSelection H p F sk.publicKey message signature.randomizer ∧
      ∀ j, eval H (signLayer p F sk d.1 j) = some (signature.layers j) := by
  unfold signedDigest at hd
  obtain ⟨signature, hsig, rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨digest, index, rfl, rfl, -, -, hlayers⟩ := eval_sign_some H p F sk message hsig
  exact ⟨signature, hsig, rfl, rfl, hlayers⟩

theorem eval_signLayer_of (sk : SecretKey) (index : ℕ) (j : Fin p.layers) {counter : Counter}
    {values : Fin p.chains → Digest}
    (hsign : eval H (WotsC.sign p sk.publicKey.parameter sk.seed j.val (treeAt p index j.val)
      (leafAt p index j.val) (eval H (layerMessage p F sk index j.val))) =
      some (counter, values)) :
    eval H (signLayer p F sk index j) =
      some ⟨counter, values, eval H (Merkle.path p sk.publicKey.parameter sk.seed j.val
        (treeAt p index j.val) (leafAt p index j.val))⟩ := by
  simp only [signLayer, eval_bind, hsign, eval_pure]

/-! ## One layer -/

/-- What the walk of the verifier reaches above layer `j` when the signature is the signer's:
the message of the next layer, and the root of the key above the top layer. -/
def layerTarget (sk : SecretKey) (index j : ℕ) : Bytes :=
  if j < p.layers then eval H (layerMessage p F sk index j)
  else bytes 16 (eval H (Merkle.topRoot p sk.publicKey.parameter sk.seed))

/-- **One layer.** A layer of a signature that reaches what the signer reaches breaks a hash of
the key, or it signs the message that the signer signs and is the layer of the signer. -/
theorem layer_sound (hp : p.Valid) (S : F.Sound) (sk : SecretKey) (signed : List Message)
    (index : ℕ) (hindex : index < 2 ^ p.totalHeight) (signature : Signature p F)
    (j : Fin p.layers) (message : Bytes) (hlen : message.length ≠ 32) {inputs : List Bytes}
    (hinputs : log H (layerStep p F sk.publicKey.parameter index signature (some message) j) ⊆
      inputs)
    (h : eval H (layerStep p F sk.publicKey.parameter index signature (some message) j) =
      some (layerTarget H p F sk index (j.val + 1))) :
    Breaks H p F S sk signed inputs ∨
      (message = eval H (layerMessage p F sk index j.val) ∧
        eval H (signLayer p F sk index j) = some (signature.layers j)) := by
  have hjlt := j.isLt
  rw [eval_layerStep_some] at h
  cases hleaf : eval H (WotsC.leafFromSignature p sk.publicKey.parameter j.val
      (treeAt p index j.val) (leafAt p index j.val) message (signature.layers j).counter
      (signature.layers j).chainValues) with
  | none =>
    rw [hleaf] at h
    exact absurd h (by simp)
  | some leafValue =>
    rw [hleaf, Option.map_some, Option.some.injEq] at h
    have hmem := fun x => (mem_log_layerStep H p F sk.publicKey.parameter index signature j
      message hleaf x).mpr
    have hlogW : log H (WotsC.leafFromSignature p sk.publicKey.parameter j.val
        (treeAt p index j.val) (leafAt p index j.val) message (signature.layers j).counter
        (signature.layers j).chainValues) ⊆ inputs := fun x hx => hinputs (hmem x (Or.inl hx))
    have hlogM : log H (Merkle.rootFromPath sk.publicKey.parameter j.val (treeAt p index j.val)
        (leafAt p index j.val) (signature.layers j).path leafValue) ⊆ inputs :=
      fun x hx => hinputs (hmem x (Or.inr hx))
    -- the tree: the leaf is the leaf of a key and the path is the signer's
    have hmerkle : Breaks H p F S sk signed inputs ∨
        (leafValue = eval H (WotsC.publicKey p sk.publicKey.parameter sk.seed j.val
            (treeAt p index j.val) (leafAt p index j.val)) ∧
          (signature.layers j).path = eval H (Merkle.path p sk.publicKey.parameter sk.seed j.val
            (treeAt p index j.val) (leafAt p index j.val)) ∧
          (j.val + 1 = p.layers → leafAt p index j.val / 2 ^ p.keptTopHeight =
            Merkle.keptPosition p sk.publicKey.parameter)) := by
      by_cases hj : j.val + 1 = p.layers
      · rw [layerTarget, if_neg (by omega)] at h
        have hroot := bytes_injective 16 h
        have ht := treeAt_top p hp hj hindex
        have hleaf0 := hleaf
        have hlogW0 := hlogW
        rw [ht] at hroot hlogM hleaf0 hlogW0 ⊢
        rcases Merkle.rootFromPath_top_sound H p hp sk.publicKey.parameter sk.seed hj
            (leafAt p index j.val) (leafAt_lt p index j.val) (signature.layers j).path leafValue
            hlogM hroot with
          ⟨hk, hl, hpth⟩ | ⟨z, i, left, right, hz, hi, hrec, hc⟩ |
            ⟨z, i, payload, hz, hilt, hk, hi, hlen, hin, heq⟩ | ⟨hk0, hne, hl⟩
        · exact Or.inr ⟨hl, hpth, fun _ => hk⟩
        · exact Or.inl (Or.inl ⟨_, _, _, hc, Hashed.topNode j.val z i hj hz hi hrec⟩)
        · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨j.val, z, i, payload, hj, hz, hilt, hk, hi, hlen,
            hin, heq⟩)))
        · obtain ⟨ends, hvalue, hin⟩ := WotsC.eval_leafFromSignature_eq_some H p _ _ _ _ _ _ _
            hleaf0
          exact Or.inl (Or.inr (Or.inl (Or.inr ⟨j.val, _, _, hj, leafAt_lt p index j.val, hk0,
            hne, length_flatten_bytes 16 _, hlogW0 hin, hvalue.symm.trans hl⟩)))
      · rw [layerTarget, if_pos (by omega), eval_layerMessage_succ] at h
        have hroot := bytes_injective 16 h
        rcases Merkle.rootFromPath_lower_sound H p sk.publicKey.parameter sk.seed j.val
            (treeAt p index j.val) (leafAt p index j.val) hj (leafAt_lt p index j.val)
            (signature.layers j).path leafValue hlogM hroot with
          ⟨hl, hpth⟩ | ⟨z, i, left, right, hz, hi, hc⟩
        · exact Or.inr ⟨hl, hpth, fun h => absurd h hj⟩
        · exact Or.inl (Or.inl ⟨_, _, _, hc, Hashed.lowerNode index j.val z i hindex (by omega)
            hz hi⟩)
    rcases hmerkle with hbad | ⟨hl, hpth, hkept⟩
    · exact Or.inl hbad
    rw [hl] at hleaf
    -- the WOTS+C key: the values are those of its chains at the digits
    obtain ⟨digit, hE, hw⟩ := WotsC.leafFromSignature_sound H p sk.publicKey.parameter sk.seed
      j.val (treeAt p index j.val) (leafAt p index j.val) message (signature.layers j).counter
      (signature.layers j).chainValues hlogW hleaf
    rcases hw with ⟨forged, hc⟩ | ⟨hends, hcanon | ⟨i, position, forged, h1, h2, hc⟩⟩
    · exact Or.inl (Or.inl ⟨_, _, _, hc, Hashed.ends index j hindex hkept⟩)
    · by_cases hused : ∃ m ∈ signed, ∃ d, signedDigest H p F sk m = some d ∧
          treeAt p d.1 j.val = treeAt p index j.val ∧ leafAt p d.1 j.val = leafAt p index j.val
      · -- a signature uses the key: compare with what it signs
        obtain ⟨m, hm, d, hd, ht, hlf⟩ := hused
        obtain ⟨honest, -, -, -, hlayers⟩ := signedDigest_eq_some H p F hd
        obtain ⟨hsign, -⟩ := eval_signLayer_some H p F sk d.1 j (hlayers j)
        have hsign0 := hsign
        rw [ht, hlf, layerMessage_congr H p F sk j.val hjlt ht hlf] at hsign
        obtain ⟨digit', hE', hv'⟩ := WotsC.eval_sign_some H p _ _ _ _ _ _ hsign
        rcases WotsC.forged_encoding H p hp sk.publicKey.parameter sk.seed j.val
            (treeAt p index j.val) (leafAt p index j.val)
            (eval H (layerMessage p F sk index j.val)) message (honest.layers j).counter
            (signature.layers j).counter (signature.layers j).chainValues hE' hE hcanon hlogW with
          ⟨hm', hc'⟩ | hc | ⟨i, hi, hin⟩
        · refine Or.inr ⟨hm', ?_⟩
          subst hm'
          rw [hc'] at hE
          have hdigit : digit = digit' := Option.some.inj (hE.symm.trans hE')
          have hval : (signature.layers j).chainValues = (honest.layers j).chainValues := by
            rw [hv']
            funext i
            rw [hcanon i, hdigit]
          have heta : ∀ s : LayerSignature p j, s = ⟨s.counter, s.chainValues, s.path⟩ :=
            fun _ => rfl
          rw [eval_signLayer_of H p F sk index j hsign, heta (signature.layers j), hc', hval,
            hpth]
        · refine Or.inl (Or.inr (Or.inr (Or.inr ⟨m, hm, d, hd, j, _, _,
            message ++ bytesBE 4 (signature.layers j).counter.toNat, hsign0, ?_, ?_⟩)))
          · rw [List.length_append, length_bytesBE]
            omega
          · rw [ht, hlf, layerMessage_congr H p F sk j.val hjlt ht hlf]
            exact hc
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨_, _, Hidden.step index j hindex i _ _ _ digit'
            hsign hE' hi, hin⟩)))
      · -- no signature uses the key: its chain ends are hidden
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨_, _, Hidden.ends index j hindex
          (fun m hm d hd hsame => hused ⟨m, hm, d, hd, hsame.1, hsame.2⟩), hends⟩)))
    · exact Or.inl (Or.inl ⟨_, _, _, hc, Hashed.step index j hindex i position h2⟩)

/-! ## All layers -/

/-- What a layer signs is not 32 bytes long, when the key of the instance is not: above the
bottom layer it is a root of 16 bytes. -/
theorem length_layerInput (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (instanceKey : Bytes) (hkey : instanceKey.length ≠ 32) :
    ∀ (j : ℕ) {message : Bytes},
      layerInput H p F parameter index signature instanceKey j = some message →
      message.length ≠ 32
  | 0, message, h => by
    rw [layerInput, Option.some.injEq] at h
    rw [← h]
    exact hkey
  | j + 1, message, h => by
    rw [layerInput] at h
    split at h
    · cases hin : layerInput H p F parameter index signature instanceKey j with
      | none =>
        rw [hin, eval_layerStep_none] at h
        exact absurd h (by simp)
      | some below =>
        rw [hin, eval_layerStep_some] at h
        obtain ⟨leafValue, -, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [length_bytes]
        omega
    · exact absurd h (by simp)

/-- **The layers.** A signature whose layers reach the root of the key from a key of an instance
breaks a hash of the key, or that key is the key of the instance and the layers are the
signer's. -/
theorem layers_sound (hp : p.Valid) (S : F.Sound) (sk : SecretKey) (signed : List Message)
    (index : ℕ) (hindex : index < 2 ^ p.totalHeight) (signature : Signature p F)
    (instanceKey : Bytes) (hkey : instanceKey.length ≠ 32) {inputs : List Bytes}
    (hinputs : log H (rootFromLayers p F sk.publicKey.parameter index signature instanceKey) ⊆
      inputs)
    (h : eval H (rootFromLayers p F sk.publicKey.parameter index signature instanceKey) =
      some (bytes 16 (eval H (Merkle.topRoot p sk.publicKey.parameter sk.seed)))) :
    Breaks H p F S sk signed inputs ∨
      (instanceKey = eval H (layerMessage p F sk index 0) ∧
        ∀ j, eval H (signLayer p F sk index j) = some (signature.layers j)) := by
  obtain ⟨heval, hlog⟩ := foldlM_finRange_invariant H p.layers
    (layerStep p F sk.publicKey.parameter index signature)
    (layerInput H p F sk.publicKey.parameter index signature instanceKey) (some instanceKey) rfl
    (fun j => by rw [layerInput, dif_pos j.isLt])
  rw [rootFromLayers_eq] at h hinputs
  rw [heval] at h
  have key : ∀ n ≤ p.layers, Breaks H p F S sk signed inputs ∨
      (layerInput H p F sk.publicKey.parameter index signature instanceKey (p.layers - n) =
          some (layerTarget H p F sk index (p.layers - n)) ∧
        ∀ j : Fin p.layers, p.layers - n ≤ j.val →
          eval H (signLayer p F sk index j) = some (signature.layers j)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine Or.inr ⟨?_, fun j hj => absurd j.isLt (by omega)⟩
      rw [Nat.sub_zero, h, layerTarget, if_neg (Nat.lt_irrefl _)]
    | succ n ih =>
      intro hn
      rcases ih (by omega) with hbad | ⟨hin, hsig⟩
      · exact Or.inl hbad
      · have hjlt : p.layers - (n + 1) < p.layers := by omega
        have hsucc : p.layers - n = p.layers - (n + 1) + 1 := by omega
        rw [hsucc, layerInput, dif_pos hjlt] at hin
        have hsub := hlog ⟨p.layers - (n + 1), hjlt⟩
        cases hmsg : layerInput H p F sk.publicKey.parameter index signature instanceKey
            (p.layers - (n + 1)) with
        | none =>
          rw [hmsg, eval_layerStep_none] at hin
          exact absurd hin (by simp)
        | some message =>
          rw [hmsg] at hin
          simp only [hmsg] at hsub
          rcases layer_sound H p F hp S sk signed index hindex signature
              ⟨p.layers - (n + 1), hjlt⟩ message
              (length_layerInput H p F _ index signature instanceKey hkey _ hmsg)
              (fun x hx => hinputs (hsub hx)) hin with
            hbad | ⟨hm, hs⟩
          · exact Or.inl hbad
          · refine Or.inr ⟨?_, fun j hj => ?_⟩
            · rw [hm, layerTarget, if_pos hjlt]
            · by_cases hj' : j.val = p.layers - (n + 1)
              · have hjeq : j = ⟨p.layers - (n + 1), hjlt⟩ := Fin.ext hj'
                rw [hjeq]
                exact hs
              · exact hsig j (by omega)
  rcases key p.layers le_rfl with hbad | ⟨h0, hsig⟩
  · exact Or.inl hbad
  · refine Or.inr ⟨?_, fun j => hsig j (by omega)⟩
    rw [Nat.sub_self, layerInput, layerTarget, if_pos hp.layers_pos, Option.some.injEq] at h0
    exact h0

/-! ## The verifier -/

/-- The key of the instance that the opening of a signature reaches. -/
def reachedKey (pk : PublicKey) (message : Message) (signature : Signature p F) : Bytes :=
  eval H (F.publicKeyFromSignature pk.parameter
    (treeAt p (digestIndex H p F pk message signature.randomizer) 0)
    (leafAt p (digestIndex H p F pk message signature.randomizer) 0)
    (digestSelection H p F pk message signature.randomizer) signature.opening)

/-- A signature verifies if its layers reach the root of the key from the key that its opening
reaches. -/
theorem eval_verify_eq_true (pk : PublicKey) (message : Message) (signature : Signature p F)
    (h : eval H (verify p F pk message signature) = true) :
    eval H (rootFromLayers p F pk.parameter
        (digestIndex H p F pk message signature.randomizer) signature
        (reachedKey H p F pk message signature)) = some (bytes 16 pk.root) := by
  rw [verify] at h
  simp only [eval_bind] at h
  unfold reachedKey digestIndex digestSelection
  split at h
  · rename_i root hr
    simp only [eval_pure, beq_iff_eq] at h
    rw [hr, h]
  · simp only [eval_pure] at h
    exact absurd h (by simp)

theorem log_fewTime_subset_verify (pk : PublicKey) (message : Message)
    (signature : Signature p F) :
    log H (F.publicKeyFromSignature pk.parameter
        (treeAt p (digestIndex H p F pk message signature.randomizer) 0)
        (leafAt p (digestIndex H p F pk message signature.randomizer) 0)
        (digestSelection H p F pk message signature.randomizer) signature.opening) ⊆
      log H (verify p F pk message signature) := by
  intro x hx
  rw [verify]
  simp only [log_bind, List.mem_append]
  exact Or.inr (Or.inl hx)

theorem log_layers_subset_verify (pk : PublicKey) (message : Message)
    (signature : Signature p F) :
    log H (rootFromLayers p F pk.parameter (digestIndex H p F pk message signature.randomizer)
        signature (reachedKey H p F pk message signature)) ⊆
      log H (verify p F pk message signature) := by
  intro x hx
  rw [verify]
  simp only [log_bind, List.mem_append]
  exact Or.inr (Or.inr (Or.inl hx))

/-- **A forgery breaks a hash or its digest is covered.** Under every hash function, for a key
whose root is the root of its top layer and the signatures of the messages `signed`: a signature
that verifies and is not the signature of its message among `signed` breaks a hash of the key;
or its message and randomizer are not those of a signature, and the signatures in the instance
of its digest cover what the digest selects. The key that an opening reaches is not 32 bytes
long: an encoding of it is then not as long as a call of the message digest. -/
theorem forgery_breaks_or_covered (hp : p.Valid) (S : F.Sound) (sk : SecretKey)
    (hroot : sk.publicKey.root = eval H (Merkle.topRoot p sk.publicKey.parameter sk.seed))
    (signed : List Message) (message : Message) (signature : Signature p F)
    (hverify : eval H (verify p F sk.publicKey message signature) = true)
    (hfresh : ¬ (message ∈ signed ∧ eval H (sign p F sk message) = some signature))
    (hlen : ∀ (tree leaf : ℕ) (selected : F.Selection) (opening : F.Opening),
      (eval H (F.publicKeyFromSignature sk.publicKey.parameter tree leaf selected
        opening)).length ≠ 32) :
    Breaks H p F S sk signed (log H (verify p F sk.publicKey message signature)) ∨
      (¬ (message ∈ signed ∧ ∃ honest, eval H (sign p F sk message) = some honest ∧
          honest.randomizer = signature.randomizer) ∧
        S.Covers
          (openedAt H p F sk signed (digestIndex H p F sk.publicKey message signature.randomizer))
          (digestSelection H p F sk.publicKey message signature.randomizer)) := by
  have hindex : digestIndex H p F sk.publicKey message signature.randomizer < 2 ^ p.totalHeight :=
    MessageDigest.index_lt p hp _
  have hfold := eval_verify_eq_true H p F sk.publicKey message signature hverify
  rw [hroot] at hfold
  rcases layers_sound H p F hp S sk signed _ hindex signature _ (hlen _ _ _ _)
      (log_layers_subset_verify H p F sk.publicKey message signature) hfold with
    hbad | ⟨hkey, hsig⟩
  · exact Or.inl hbad
  · rcases S.sound H sk.publicKey.parameter sk.seed _ _ _ signature.opening
        (openedAt H p F sk signed (digestIndex H p F sk.publicKey message signature.randomizer)) _
        (log_fewTime_subset_verify H p F sk.publicKey message signature) hkey with
      ⟨address, forged, honest, hc, hh⟩ | ⟨hopening, hcover⟩
    · exact Or.inl (Or.inl ⟨address, forged, honest, hc,
        Hashed.fewTime _ hindex address honest hh⟩)
    · by_cases hdig : message ∈ signed ∧ ∃ honest, eval H (sign p F sk message) = some honest ∧
          honest.randomizer = signature.randomizer
      · exfalso
        obtain ⟨hm, honest, hhonest, hR⟩ := hdig
        refine hfresh ⟨hm, ?_⟩
        rw [hhonest]
        obtain ⟨digest, index, rfl, rfl, -, hop, hlayers⟩ :=
          eval_sign_some H p F sk message hhonest
        rw [hR] at hop hlayers
        have hl : honest.layers = signature.layers :=
          funext fun j => Option.some.inj ((hlayers j).symm.trans (hsig j))
        have heta : ∀ s : Signature p F, s = ⟨s.randomizer, s.opening, s.layers⟩ := fun _ => rfl
        rw [heta honest, heta signature, hR, hop, hl]
        exact congrArg some (congrArg (fun o => (⟨_, o, _⟩ : Signature p F)) hopening.symm)
      · rcases hcover with hcov | ⟨address, payload, hh, hin⟩
        · exact Or.inr ⟨hdig, hcov⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨address, payload,
            Hidden.fewTime _ hindex address payload hh, hin⟩)))

end Sphincs.LeanSphincs
