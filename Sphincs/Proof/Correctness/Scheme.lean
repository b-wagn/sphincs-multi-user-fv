import Sphincs.Proof.Correctness.Merkle
import Sphincs.Proof.Correctness.Fors
import Sphincs.Proof.Correctness.Forest

/-!
# The scheme under one hash function

A signature that the signer returns verifies, whatever the hash function: the opening reaches the
key of its instance, every WOTS+C signature the leaf of its key, and every path the root of its
tree, up to the root of the key. The signer may still return `⊥`.
-/

namespace Sphincs.LeanSphincs

/-- A few-time signature is correct: under every hash function the opening of a selection reaches
the key of its instance. -/
def FewTime.Correct (F : FewTime) : Prop :=
  ∀ (H : HashFun) (parameter : Digest) (seed : Seed) (tree leaf : ℕ) (selected : F.Selection),
    eval H (F.publicKeyFromSignature parameter tree leaf selected
        (eval H (F.sign parameter seed tree leaf selected))) =
      eval H (F.publicKey parameter seed tree leaf)

theorem fors_correct (k a : ℕ) : (fors k a).Correct := by
  intro H parameter seed tree leaf selected
  simp only [fors, eval_bind, eval_pure]
  exact congrArg (bytes 16)
    (Fors.eval_publicKeyFromSignature_sign H k a parameter seed tree leaf selected)

theorem forest_correct (T : ℕ) : (forest T).Correct := by
  intro H parameter seed tree leaf selected
  simp only [forest, eval_bind, eval_pure]
  exact congrArg (Forest.keyBytes T)
    (Forest.eval_publicKeyFromSignature_sign H T parameter seed tree leaf selected)

/-! ## Heights -/

namespace Params

variable {p : Params}

theorem Valid.lowerHeight_mul_le (hp : p.Valid) :
    p.lowerHeight * (p.layers - 1) ≤ p.totalHeight :=
  (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hp.lower_le

theorem Valid.bottomHeight_le (hp : p.Valid) : p.bottomHeight ≤ p.totalHeight := by
  unfold bottomHeight layerHeight topHeight
  split
  · exact Nat.sub_le _ _
  · exact (Nat.le_mul_of_pos_right _ hp.layers_pos).trans hp.lower_le

theorem Valid.indexBytes_le (hp : p.Valid) : p.indexBytes ≤ 32 := by
  have h1 := hp.totalHeight_le
  have h2 := hp.bottomHeight_le
  unfold indexBytes treeIndexBytes leafIndexBytes
  omega

/-- The top layer ends at the height of the key. -/
theorem Valid.top_heights (hp : p.Valid) {j : ℕ} (hj : j + 1 = p.layers) :
    p.heightBelow j + p.layerHeight j = p.totalHeight := by
  have h := hp.lowerHeight_mul_le
  have hj' : p.layers - 1 = j := by omega
  rw [hj'] at h
  unfold heightBelow layerHeight topHeight
  rw [if_pos hj, hj']
  omega

/-- The kept subtree of the top layer ends at the kept height. -/
theorem Valid.kept_heights (hp : p.Valid) {j : ℕ} (hj : j + 1 = p.layers) :
    p.heightBelow j + p.keptTopHeight = p.keptHeight := by
  have h := hp.below_le_kept
  have hj' : p.layers - 1 = j := by omega
  rw [hj'] at h
  unfold heightBelow keptTopHeight
  rw [hj']
  omega

theorem Valid.keptTopHeight_le (hp : p.Valid) : p.keptTopHeight ≤ p.topHeight := by
  have h := hp.kept_le
  unfold keptTopHeight topHeight
  omega

end Params

variable (H : HashFun) (p : Params) (F : FewTime)

/-! ## The index -/

namespace MessageDigest

/-- The index has `h` bits. -/
theorem index_lt (hp : p.Valid) (digest : Bytes) : index p digest < 2 ^ p.totalHeight := by
  have hb := hp.bottomHeight_le
  have htree : tree p digest < 2 ^ (p.totalHeight - p.bottomHeight) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hleaf : leaf p digest < 2 ^ p.bottomHeight := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow : 2 ^ p.totalHeight = 2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight := by
    rw [← pow_add]
    congr 1
    omega
  rw [index, hpow]
  calc tree p digest * 2 ^ p.bottomHeight + leaf p digest
      < tree p digest * 2 ^ p.bottomHeight + 2 ^ p.bottomHeight := by omega
    _ = (tree p digest + 1) * 2 ^ p.bottomHeight := (Nat.succ_mul _ _).symm
    _ ≤ 2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight :=
      Nat.mul_le_mul_right _ htree

/-- The index is read from the first `TB + LB` bytes. -/
theorem index_congr {digest digest' : Bytes}
    (h : digest.take p.indexBytes = digest'.take p.indexBytes) :
    index p digest = index p digest' := by
  have htree : digest.take p.treeIndexBytes = digest'.take p.treeIndexBytes := by
    have := congrArg (List.take p.treeIndexBytes) h
    simpa [List.take_take, Params.indexBytes] using this
  have hleaf : (digest.drop p.treeIndexBytes).take p.leafIndexBytes =
      (digest'.drop p.treeIndexBytes).take p.leafIndexBytes := by
    have := congrArg (List.drop p.treeIndexBytes) h
    simpa [List.drop_take, Params.indexBytes] using this
  rw [index, index, tree, tree, leaf, leaf, htree, hleaf]

end MessageDigest

/-- The first bytes of a concatenation are those of its first part. -/
theorem take_flatten_ofFn {n : ℕ} (f : Fin n → Bytes) (hn : 0 < n) {k : ℕ}
    (hk : k ≤ (f ⟨0, hn⟩).length) :
    ((List.ofFn f).flatten).take k = (f ⟨0, hn⟩).take k := by
  cases n with
  | zero => omega
  | succ n =>
    have hk' : k ≤ (f 0).length := hk
    rw [List.ofFn_succ, List.flatten_cons, List.take_append_of_le_length hk']
    rfl

theorem eval_call_length (pk : PublicKey) (message : Message) (randomizer : Digest) (i : ℕ) :
    (eval H (MessageDigest.call pk message randomizer i)).length = 32 := by
  rw [MessageDigest.call, eval_bind, eval_pure, bytes, List.length_ofFn]

theorem eval_digest (pk : PublicKey) (message : Message) (randomizer : Digest) :
    eval H (MessageDigest.digest p F pk message randomizer) =
      ((List.ofFn fun i : Fin (digestCalls p F) =>
        eval H (MessageDigest.call pk message randomizer i.val)).flatten).take
          (digestBytes p F) := by
  rw [MessageDigest.digest]
  simp only [eval_bind, eval_pure, eval_sequenceFin]

/-- The index of a digest is that of its first call: this is what the signer grinds on. -/
theorem index_eval_digest (hp : p.Valid) (pk : PublicKey) (message : Message)
    (randomizer : Digest) :
    MessageDigest.index p (eval H (MessageDigest.digest p F pk message randomizer)) =
      MessageDigest.index p (eval H (MessageDigest.call pk message randomizer 0)) := by
  refine MessageDigest.index_congr p ?_
  have hmin : min p.indexBytes (digestBytes p F) = p.indexBytes :=
    Nat.min_eq_left (by unfold digestBytes; omega)
  rw [eval_digest, List.take_take, hmin]
  rcases Nat.eq_zero_or_pos (digestCalls p F) with h0 | hpos
  · have hbytes : p.indexBytes = 0 := by
      unfold digestCalls digestBytes at h0
      omega
    rw [hbytes, List.take_zero, List.take_zero]
  · exact take_flatten_ofFn _ hpos (by rw [eval_call_length]; exact hp.indexBytes_le)

/-! ## The layers -/

theorem treeAt_top (hp : p.Valid) {index j : ℕ} (hj : j + 1 = p.layers)
    (hindex : index < 2 ^ p.totalHeight) : treeAt p index j = 0 := by
  rw [treeAt, hp.top_heights hj, Nat.div_eq_of_lt hindex]

theorem leafAt_lt (index j : ℕ) : leafAt p index j < 2 ^ p.layerHeight j :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A leaf of the top layer lies under the node of the kept height that its index lies under. -/
theorem leafAt_top (hp : p.Valid) {index j : ℕ} (hj : j + 1 = p.layers)
    (hindex : index < 2 ^ p.totalHeight) :
    leafAt p index j / 2 ^ p.keptTopHeight = index / 2 ^ p.keptHeight := by
  have hlt : index / 2 ^ p.heightBelow j < 2 ^ p.layerHeight j := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm (p.layerHeight j),
      hp.top_heights hj]
    exact hindex
  rw [leafAt, Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, ← pow_add, hp.kept_heights hj]

theorem eval_layerMessage_succ (sk : SecretKey) (index j : ℕ) :
    eval H (layerMessage p F sk index (j + 1)) =
      bytes 16 (eval H (Merkle.lowerRoot p sk.publicKey.parameter sk.seed j (treeAt p index j))) := by
  rw [layerMessage, eval_bind, eval_pure]

/-- A fold over the indices below `n` that keeps an invariant. -/
theorem foldl_finRange_invariant {β : Type} :
    ∀ (n : ℕ) (g : β → Fin n → β) (acc : ℕ → β) (init : β), init = acc 0 →
      (∀ j : Fin n, g (acc j.val) j = acc (j.val + 1)) → (List.finRange n).foldl g init = acc n
  | 0, _, _, _, h0, _ => by simpa using h0
  | n + 1, g, acc, init, h0, hstep => by
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map,
      foldl_finRange_invariant n (fun b i => g b i.castSucc) acc init h0
        (fun j => hstep j.castSucc), List.foldl_cons, List.foldl_nil]
    exact hstep (Fin.last n)

/-! ## The signer -/

/-- The randomizer that the signer finds lands in the kept subtree. -/
theorem eval_grind_some (sk : SecretKey) (message : Message) (step : Digest) (attempts : ℕ)
    (start : Digest) {randomizer : Digest}
    (h : eval H (grind p sk message step attempts start) = some randomizer) :
    Merkle.Landed p sk.publicKey.parameter
      (MessageDigest.index p (eval H (MessageDigest.call sk.publicKey message randomizer 0))) := by
  induction attempts generalizing start with
  | zero =>
    rw [grind, eval_pure] at h
    exact absurd h (by simp)
  | succ attempts ih =>
    rw [grind, eval_bind, eval_ite] at h
    split at h
    · rename_i hland
      rw [eval_pure, Option.some.injEq] at h
      rw [← h]
      exact hland
    · exact ih _ h

theorem eval_signLayer_some (sk : SecretKey) (index : ℕ) (j : Fin p.layers)
    {layer : LayerSignature p j} (h : eval H (signLayer p F sk index j) = some layer) :
    eval H (WotsC.sign p sk.publicKey.parameter sk.seed j.val (treeAt p index j.val)
        (leafAt p index j.val) (eval H (layerMessage p F sk index j.val))) =
      some (layer.counter, layer.chainValues) ∧
    layer.path = eval H (Merkle.path p sk.publicKey.parameter sk.seed j.val
      (treeAt p index j.val) (leafAt p index j.val)) := by
  simp only [signLayer, eval_bind] at h
  cases hs : eval H (WotsC.sign p sk.publicKey.parameter sk.seed j.val (treeAt p index j.val)
      (leafAt p index j.val) (eval H (layerMessage p F sk index j.val))) with
  | none =>
    simp only [hs, eval_pure] at h
    exact absurd h (by simp)
  | some pair =>
    obtain ⟨counter, values⟩ := pair
    simp only [hs, eval_bind, eval_pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- What a signature is made of. -/
theorem eval_sign_some (sk : SecretKey) (message : Message) {signature : Signature p F}
    (h : eval H (sign p F sk message) = some signature) :
    ∃ digest index,
      digest = eval H (MessageDigest.digest p F sk.publicKey message signature.randomizer) ∧
      index = MessageDigest.index p digest ∧
      Merkle.Landed p sk.publicKey.parameter (MessageDigest.index p
        (eval H (MessageDigest.call sk.publicKey message signature.randomizer 0))) ∧
      signature.opening = eval H (F.sign sk.publicKey.parameter sk.seed (treeAt p index 0)
        (leafAt p index 0) (MessageDigest.selection p F digest)) ∧
      ∀ j, eval H (signLayer p F sk index j) = some (signature.layers j) := by
  rw [sign, eval_bind] at h
  rcases hw : eval H (randomizerWalk sk message) with ⟨start, step⟩
  simp only [hw, eval_bind] at h
  cases hg : eval H (grind p sk message step attemptLimit start) with
  | none =>
    simp only [hg, eval_pure] at h
    exact absurd h (by simp)
  | some randomizer =>
    simp only [hg, eval_bind] at h
    cases hl : eval H (sequenceOption fun j => signLayer p F sk (MessageDigest.index p
        (eval H (MessageDigest.digest p F sk.publicKey message randomizer))) j) with
    | none =>
      simp only [hl, eval_pure] at h
      exact absurd h (by simp)
    | some layers =>
      simp only [hl, eval_pure, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, eval_grind_some H p sk message step attemptLimit start hg, rfl,
        eval_sequenceOption_some H _ layers hl⟩

/-! ## Correctness -/

/-- **A signature that the signer returns verifies**, for a key whose root is the root of its top
layer. -/
theorem eval_verify_sign (hp : p.Valid) (hF : F.Correct) (sk : SecretKey) (message : Message)
    (hroot : sk.publicKey.root = eval H (Merkle.topRoot p sk.publicKey.parameter sk.seed))
    {signature : Signature p F} (h : eval H (sign p F sk message) = some signature) :
    eval H (verify p F sk.publicKey message signature) = true := by
  obtain ⟨digest, index, hdigest, hindex, hland, hopening, hlayers⟩ :=
    eval_sign_some H p F sk message h
  have hlt : index < 2 ^ p.totalHeight := by
    rw [hindex]
    exact MessageDigest.index_lt p hp digest
  rw [← index_eval_digest H p F hp, ← hdigest, ← hindex] at hland
  have hkey : eval H (F.publicKeyFromSignature sk.publicKey.parameter (treeAt p index 0)
        (leafAt p index 0) (MessageDigest.selection p F digest) signature.opening) =
      eval H (layerMessage p F sk index 0) := by
    rw [hopening, hF]
    rfl
  have hfold : eval H (rootFromLayers p F sk.publicKey.parameter index signature
        (eval H (layerMessage p F sk index 0))) =
      some (bytes 16 (eval H (Merkle.topRoot p sk.publicKey.parameter sk.seed))) := by
    rw [rootFromLayers, eval_foldlM]
    refine (foldl_finRange_invariant _ _
      (fun n => if n < p.layers then some (eval H (layerMessage p F sk index n))
        else some (bytes 16 (eval H (Merkle.topRoot p sk.publicKey.parameter sk.seed))))
      _ (by rw [if_pos hp.layers_pos]) fun j => ?_).trans (if_neg (Nat.lt_irrefl _))
    obtain ⟨hsign, hpath⟩ := eval_signLayer_some H p F sk index j (hlayers j)
    have hleaf := WotsC.eval_leafFromSignature_sign H p _ _ _ _ _ _ hsign
    simp only [if_pos j.isLt, eval_bind, eval_pure, hleaf, hpath]
    by_cases htop : j.val + 1 < p.layers
    · rw [if_pos htop, Merkle.eval_rootFromPath_lower H p _ _ _ _ _ (by omega)
        (leafAt_lt p index j.val), eval_layerMessage_succ]
    · have hj : j.val + 1 = p.layers := by omega
      rw [if_neg htop, treeAt_top p hp hj hlt,
        Merkle.eval_rootFromPath_top H p _ _ hj _ hp.keptTopHeight_le
          (by rw [leafAt_top p hp hj hlt]; exact hland)]
  rw [verify]
  simp only [eval_bind]
  rw [← hdigest, ← hindex, hkey, hfold]
  simp only [eval_pure, hroot, beq_self_eq_true]

theorem eval_keygenFromSeed (seed : Seed) :
    eval H (keygenFromSeed p seed) =
      (⟨firstHalf (H (Hashing.seedInput seed 0)),
          eval H (Merkle.topRoot p (firstHalf (H (Hashing.seedInput seed 0))) seed)⟩,
        ⟨seed, H (Hashing.seedInput seed 1), ⟨firstHalf (H (Hashing.seedInput seed 0)),
          eval H (Merkle.topRoot p (firstHalf (H (Hashing.seedInput seed 0))) seed)⟩⟩) := by
  rw [keygenFromSeed]
  simp only [eval_bind, eval_pure, eval_hash]

/-- **Correctness under every hash function**: a signature that the signer returns for a
generated key verifies under its public key. -/
theorem eval_verify_sign_keygenFromSeed (hp : p.Valid) (hF : F.Correct) (seed : Seed)
    (message : Message) {signature : Signature p F}
    (h : eval H (sign p F (eval H (keygenFromSeed p seed)).2 message) = some signature) :
    eval H (verify p F (eval H (keygenFromSeed p seed)).1 message signature) = true := by
  have hk := eval_keygenFromSeed H p seed
  have hpk : (eval H (keygenFromSeed p seed)).2.publicKey = (eval H (keygenFromSeed p seed)).1 := by
    rw [hk]
  rw [← hpk]
  exact eval_verify_sign H p F hp hF _ message (by rw [hk]) h

end Sphincs.LeanSphincs
