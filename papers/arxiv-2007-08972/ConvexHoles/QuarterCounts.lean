import ConvexHoles.HortonSelection
import ConvexHoles.PrefixCounts
import ConvexHoles.QuarterCube

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

private def tailFour (x y z w : Prefix) : Fin 4 → Prefix :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun _ => w)))

private def boxCount {m : ℕ} (Y : Finset (BinaryPoint 5 m)) (p x y z w : Prefix) : ℕ :=
  (prefixCell Y (Fin.cons p (tailFour x y z w))).card

private theorem split_match_count {α : Type*} {m : ℕ} (Y : Finset α) (f : α → BinaryWord m)
    (R : α → Prop) (p : Prefix) (room : p.len < m) :
    (Y.filter (fun t => R t ∧ (p.child false).Matches (f t))).card +
    (Y.filter (fun t => R t ∧ (p.child true).Matches (f t))).card =
    (Y.filter (fun t => R t ∧ p.Matches (f t))).card := by
  classical
  have disj : Disjoint (Y.filter (fun t => R t ∧ (p.child false).Matches (f t)))
      (Y.filter (fun t => R t ∧ (p.child true).Matches (f t))) := by
    refine disjoint_left.mpr ?_
    intro t h₀ h₁
    have eq := Prefix.matches_unique (mem_filter.mp h₀).2.2 (mem_filter.mp h₁).2.2 rfl
    have val := congrArg (fun v : Prefix => v.addr.val) eq
    simp [Prefix.child] at val
  rw [← card_union_of_disjoint disj]
  congr 1
  ext t
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨hy, hr, h⟩ | ⟨hy, hr, h⟩) <;>
      exact ⟨hy, hr, by simpa using Prefix.matches_parent h⟩
  · rintro ⟨hy, hr, h⟩
    rcases Prefix.child_cases h room with h | h
    · exact Or.inl ⟨hy, hr, h⟩
    · exact Or.inr ⟨hy, hr, h⟩

private theorem split_x {m : ℕ} (Y : Finset (BinaryPoint 5 m)) (p x y z w : Prefix)
    (room : x.len < m) :
    boxCount Y p (x.child false) y z w + boxCount Y p (x.child true) y z w =
    boxCount Y p x y z w := by
  simpa [boxCount, prefixCell, tailFour, Fin.forall_fin_succ, and_left_comm, and_assoc, and_comm]
    using split_match_count Y (fun v => v 1)
      (fun v => p.Matches (v 0) ∧ y.Matches (v 2) ∧ z.Matches (v 3) ∧ w.Matches (v 4)) x room

private theorem split_y {m : ℕ} (Y : Finset (BinaryPoint 5 m)) (p x y z w : Prefix)
    (room : y.len < m) :
    boxCount Y p x (y.child false) z w + boxCount Y p x (y.child true) z w =
    boxCount Y p x y z w := by
  simpa [boxCount, prefixCell, tailFour, Fin.forall_fin_succ, and_left_comm, and_assoc, and_comm]
    using split_match_count Y (fun v => v 2)
      (fun v => p.Matches (v 0) ∧ x.Matches (v 1) ∧ z.Matches (v 3) ∧ w.Matches (v 4)) y room

private theorem split_z {m : ℕ} (Y : Finset (BinaryPoint 5 m)) (p x y z w : Prefix)
    (room : z.len < m) :
    boxCount Y p x y (z.child false) w + boxCount Y p x y (z.child true) w =
    boxCount Y p x y z w := by
  simpa [boxCount, prefixCell, tailFour, Fin.forall_fin_succ, and_left_comm, and_assoc, and_comm]
    using split_match_count Y (fun v => v 3)
      (fun v => p.Matches (v 0) ∧ x.Matches (v 1) ∧ y.Matches (v 2) ∧ w.Matches (v 4)) z room

private theorem box_exact {m n : ℕ} {Y : Finset (BinaryPoint 5 m)}
    (net : BinaryAlmostNet Y n 2 0) (p x y z w : Prefix)
    (depth : p.len + x.len + y.len + z.len + w.len = n) : boxCount Y p x y z w = 2 := by
  let a : Fin 5 → Prefix := Fin.cons p (tailFour x y z w)
  have total : (∑ i, (a i).len) = n := by
    simpa [a, tailFour, Fin.sum_univ_succ, Nat.add_assoc] using depth
  have ⟨lo, hi⟩ := net.boxes a total.le
  rw [total] at lo hi
  norm_num at lo hi
  exact_mod_cast le_antisymm hi lo

private theorem prefix_is_child (p : Prefix) (pos : 0 < p.len) :
    ∃ b : Bool, p.parent.child b = p := by
  have hs : p.Matches p.addr := by simp [Prefix.Matches]
  have room : p.parent.len < p.len := by change p.len - 1 < p.len; omega
  have len (b : Bool) : (p.parent.child b).len = p.len := by
    change p.len - 1 + 1 = p.len
    omega
  rcases Prefix.child_cases (Prefix.matches_parent hs) room with h | h
  · exact ⟨false, Prefix.matches_unique h hs (len false)⟩
  · exact ⟨true, Prefix.matches_unique h hs (len true)⟩

/-- When all four tail prefixes are nonempty, a cell of total depth n in an
exact multiplicity-two net contains at most one point in any prescribed
quarter of its first-coordinate bin. -/
theorem quarter_cell_le_one {m n : ℕ} {Y : Finset (BinaryPoint 5 m)}
    (net : BinaryAlmostNet Y n 2 0) (p : Prefix) (a : Fin 4 → Prefix)
    (level : p.len + ∑ i, (a i).len = n) (nonempty : ∀ i, 0 < (a i).len) (b c : Bool) :
    (prefixCell Y (Fin.cons ((p.child b).child c) a)).card ≤ 1 := by
  let x := (a 0).parent
  let y := (a 1).parent
  let z := (a 2).parent
  let w := a 3
  obtain ⟨i, hi⟩ := prefix_is_child (a 0) (nonempty 0)
  obtain ⟨j, hj⟩ := prefix_is_child (a 1) (nonempty 1)
  obtain ⟨k, hk⟩ := prefix_is_child (a 2) (nonempty 2)
  have tail : a = tailFour (x.child i) (y.child j) (z.child k) w := by
    funext l
    refine Fin.cases hi.symm (fun l => ?_) l
    refine Fin.cases hj.symm (fun l => ?_) l
    refine Fin.cases hk.symm (fun l => ?_) l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    rfl
  rw [tail] at level ⊢
  simp [tailFour, Fin.sum_univ_succ, Prefix.child] at level
  have nm : n ≤ m := net_level_le_word net
  have rx : x.len < m := by omega
  have ry : y.len < m := by omega
  have rz : z.len < m := by omega
  let h (v : Bool × Bool × Bool) :=
    boxCount Y (p.child b) (x.child v.1) (y.child v.2.1) (z.child v.2.2) w
  let q (v : Bool × Bool × Bool) :=
    boxCount Y ((p.child b).child c) (x.child v.1) (y.child v.2.1) (z.child v.2.2) w
  apply quarterCube_le_one h q (v := (i,j,k))
  · intro v
    apply card_le_card
    intro t ht
    obtain ⟨inY, hm⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨inY, Fin.forall_fin_succ.mpr ⟨?_, fun l => hm l.succ⟩⟩
    exact Prefix.parent_child (p.child b) c ▸ Prefix.matches_parent (hm 0)
  · intro j k
    dsimp only [h]
    rw [split_x _ _ _ _ _ _ rx]
    apply box_exact net
    simp [Prefix.child]; omega
  · intro i k
    dsimp only [h]
    rw [split_y _ _ _ _ _ _ ry]
    apply box_exact net
    simp [Prefix.child]; omega
  · intro i j
    dsimp only [h]
    rw [split_z _ _ _ _ _ _ rz]
    apply box_exact net
    simp [Prefix.child]; omega
  · intro i
    dsimp only [q]
    rw [Nat.add_assoc (_ + _) _ _, split_z _ _ _ _ _ _ rz, split_z _ _ _ _ _ _ rz,
      split_y _ _ _ _ _ _ ry]
    apply box_exact net
    simp [Prefix.child]; omega
  · intro j
    dsimp only [q]
    rw [Nat.add_assoc (_ + _) _ _, split_z _ _ _ _ _ _ rz, split_z _ _ _ _ _ _ rz,
      split_x _ _ _ _ _ _ rx]
    apply box_exact net
    simp [Prefix.child]; omega
  · intro k
    dsimp only [q]
    rw [Nat.add_assoc (_ + _) _ _, split_y _ _ _ _ _ _ ry, split_y _ _ _ _ _ _ ry,
      split_x _ _ _ _ _ _ rx]
    apply box_exact net
    simp [Prefix.child]; omega

end
end ConvexHoles
