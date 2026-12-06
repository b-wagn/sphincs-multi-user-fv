import Sphincs.Proof.Soundness.Path
import Sphincs.Proof.Soundness.Collision

/-!
# Folds of hashes

A fold whose steps hash two children under the address of their parent. A fold that reaches a
node of a tree started at the leaf below it and used its siblings, or one of its steps is a
collision with the hash of that tree at the same address.
-/

namespace Sphincs.LeanSphincs

variable (H : HashFun)

/-- The hash of two children under the address of their parent. -/
def hashStep (parameter : Digest) (addr : ℕ → ℕ → Address) (z i : ℕ) (left right : Digest) :
    Digest :=
  firstHalf (H (Hashing.tweakableInput parameter (addr z i) (bytes 16 left ++ bytes 16 right)))

theorem bytes_append_injective {l r l' r' : Digest}
    (h : bytes 16 l ++ bytes 16 r = bytes 16 l' ++ bytes 16 r') : l = l' ∧ r = r' := by
  have h' := List.append_inj h (by rw [length_bytes, length_bytes])
  exact ⟨bytes_injective 16 h'.1, bytes_injective 16 h'.2⟩

/-- The input that a fold hashes at height `z`: the value it reached and the sibling, in
order. -/
def climbInput (parameter : Digest) (addr : ℕ → ℕ → Address) (leaf z : ℕ)
    (value sibling : Digest) : Bytes :=
  Hashing.tweakableInput parameter (addr (z + 1) (leaf / 2 ^ (z + 1)))
    (if leaf / 2 ^ z % 2 = 0 then bytes 16 value ++ bytes 16 sibling
      else bytes 16 sibling ++ bytes 16 value)

theorem climb_hashStep_succ (parameter : Digest) (addr : ℕ → ℕ → Address) (leaf : ℕ)
    (path : ℕ → Digest) (value : Digest) (z : ℕ) :
    climb (hashStep H parameter addr) leaf path value (z + 1) =
      firstHalf (H (climbInput parameter addr leaf z
        (climb (hashStep H parameter addr) leaf path value z) (path z))) := by
  rw [climb, climbInput]
  split <;> rfl

theorem div_two_pow_lt {leaf height z : ℕ} (hleaf : leaf < 2 ^ height) (hz : z < height) :
    leaf / 2 ^ (z + 1) < 2 ^ (height - (z + 1)) := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add]
  have : z + 1 + (height - (z + 1)) = height := by omega
  rwa [this]

/-- The value of a monadic fold over the heights is the fold of the path. -/
theorem eval_foldlM_climb (step : ℕ → ℕ → Digest → Digest → Digest) (leaf : ℕ) {height : ℕ}
    (path : Fin height → Digest) (f : Digest → Fin height → Det Digest)
    (heval : ∀ value z, eval H (f value z) =
      if leaf / 2 ^ z.val % 2 = 0 then step (z.val + 1) (leaf / 2 ^ (z.val + 1)) value (path z)
      else step (z.val + 1) (leaf / 2 ^ (z.val + 1)) (path z) value) (init : Digest) :
    eval H ((List.finRange height).foldlM f init) =
      climb step leaf (extendPath path) init height := by
  rw [eval_foldlM]
  simp only [heval]
  exact foldl_finRange_eq_climb step leaf height path init

/-- A monadic fold over the heights hashes one input per height. -/
theorem log_foldlM_climb (step : ℕ → ℕ → Digest → Digest → Digest) (leaf : ℕ)
    (g : ℕ → Digest → Digest → Bytes) :
    ∀ {height : ℕ} (path : Fin height → Digest) (f : Digest → Fin height → Det Digest),
      (∀ value z, eval H (f value z) =
        if leaf / 2 ^ z.val % 2 = 0 then step (z.val + 1) (leaf / 2 ^ (z.val + 1)) value (path z)
        else step (z.val + 1) (leaf / 2 ^ (z.val + 1)) (path z) value) →
      (∀ value z, log H (f value z) = [g z.val value (path z)]) → ∀ init : Digest,
      log H ((List.finRange height).foldlM f init) =
        (List.range height).map fun z =>
          g z (climb step leaf (extendPath path) init z) (extendPath path z)
  | 0, _, _, _, _, _ => by simp
  | height + 1, path, f, heval, hlog, init => by
    have hpath : ∀ y < height,
        extendPath (fun z : Fin height => path z.castSucc) y = extendPath path y := by
      intro y hy
      rw [extendPath, extendPath, dif_pos hy, dif_pos (by omega)]
      rfl
    have hclimb : ∀ z ≤ height,
        climb step leaf (extendPath fun z : Fin height => path z.castSucc) init z =
          climb step leaf (extendPath path) init z :=
      fun z hz => climb_congr _ leaf init z fun y hy => hpath y (by omega)
    have ih := log_foldlM_climb step leaf g (fun z => path z.castSucc)
      (fun value z => f value z.castSucc) (fun value z => heval value z.castSucc)
      (fun value z => hlog value z.castSucc) init
    have hv := eval_foldlM_climb H step leaf (fun z => path z.castSucc)
      (fun value z => f value z.castSucc) (fun value z => heval value z.castSucc) init
    have hlast : extendPath path height = path (Fin.last height) :=
      extendPath_val path (Fin.last height)
    rw [List.finRange_succ_last, List.foldlM_append, List.foldlM_map, log_bind, List.range_succ,
      List.map_append, ih, hv, List.foldlM_cons, log_bind, hlog, List.foldlM_nil, log_pure,
      List.append_nil, hclimb height le_rfl, List.map_cons, List.map_nil, hlast]
    congr 1
    exact List.map_congr_left fun z hz => by
      rw [hclimb z (List.mem_range.mp hz).le, hpath z (List.mem_range.mp hz)]

/-- **A fold that reaches a node.** `N z i` is node `i` at height `z` of a tree whose nodes above
`leaf` are the hashes of their children. A fold that reaches the node above `leaf` at `height`
started at the leaf and used its siblings, or it hashed a collision with a node. -/
theorem climb_hashStep_sound (parameter : Digest) (addr : ℕ → ℕ → Address) (leaf : ℕ)
    (path : ℕ → Digest) (value : Digest) {inputs : List Bytes} (N : ℕ → ℕ → Digest) (height : ℕ)
    (hN : ∀ z < height, N (z + 1) (leaf / 2 ^ (z + 1)) =
      hashStep H parameter addr (z + 1) (leaf / 2 ^ (z + 1)) (N z (2 * (leaf / 2 ^ (z + 1))))
        (N z (2 * (leaf / 2 ^ (z + 1)) + 1)))
    (hmem : ∀ z < height, climbInput parameter addr leaf z
      (climb (hashStep H parameter addr) leaf path value z) (path z) ∈ inputs)
    (h : climb (hashStep H parameter addr) leaf path value height = N height (leaf / 2 ^ height)) :
    (value = N 0 leaf ∧ ∀ z < height, path z = N z (Nat.xor (leaf / 2 ^ z) 1)) ∨
      ∃ z left right, z < height ∧
        Collision H parameter inputs (addr (z + 1) (leaf / 2 ^ (z + 1)))
          (bytes 16 left ++ bytes 16 right)
          (bytes 16 (N z (2 * (leaf / 2 ^ (z + 1)))) ++
            bytes 16 (N z (2 * (leaf / 2 ^ (z + 1)) + 1))) := by
  rcases climb_sound N (hashStep H parameter addr) leaf path value height h with
    ⟨hclimb, hpath⟩ | ⟨z, hz, hreach, hne⟩
  · refine Or.inl ⟨?_, hpath⟩
    have h0 := hclimb 0 (Nat.zero_le _)
    rwa [pow_zero, Nat.div_one] at h0
  · refine Or.inr ?_
    have hin := hmem z hz
    rw [climb_hashStep_succ, hN z hz] at hreach
    unfold climbInput at hin hreach
    have hdiv := div_two_pow_succ leaf z
    by_cases hbit : leaf / 2 ^ z % 2 = 0
    · rw [if_pos hbit] at hin hreach
      refine ⟨z, _, _, hz, ⟨fun heq => ?_, hin, hreach, by simp [length_bytes]⟩⟩
      obtain ⟨h1, h2⟩ := bytes_append_injective heq
      rw [hdiv, (children_of_even (N z) hbit).1] at h1
      rw [hdiv, (children_of_even (N z) hbit).2] at h2
      exact hne.elim (fun h => h h1) (fun h => h h2)
    · rw [if_neg hbit] at hin hreach
      refine ⟨z, _, _, hz, ⟨fun heq => ?_, hin, hreach, by simp [length_bytes]⟩⟩
      obtain ⟨h1, h2⟩ := bytes_append_injective heq
      rw [hdiv, (children_of_odd (N z) hbit).1] at h1
      rw [hdiv, (children_of_odd (N z) hbit).2] at h2
      exact hne.elim (fun h => h h2) (fun h => h h1)

end Sphincs.LeanSphincs
