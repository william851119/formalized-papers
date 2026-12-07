import ConvexHoles.HexagonOrder

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- The next vertex in a cyclic listing, including the closing edge. -/
def successor {n : ℕ} [NeZero n] (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else 0

theorem successor_ne {n : ℕ} [NeZero n] (size : 2≤n) (i : Fin n) : successor i≠i := by
  intro eq
  have := congrArg Fin.val eq
  unfold successor at this
  split at this
  · simp at this
  · simp at this; omega

/-- Every directed edge of a positively ordered polygon supports its hull. -/
theorem edge_orientation {n : ℕ} [NeZero n] (_size : 2≤n) {p : Fin n → Pt} (turns : PositiveTurns p)
    (i j : Fin n) (ji : j≠i) (js : j≠successor i) :
    0<planarOrientation (p i) (p (successor i)) (p j) := by
  have a : j.val≠i.val := fun e => ji (Fin.ext e)
  by_cases h : i.val+1<n
  · have succ : (successor i).val=i.val+1 := by simp [successor,h]
    have b : j.val≠i.val+1 := fun e => js (Fin.ext (e.trans succ.symm))
    have small : i<successor i := by change i.val<(successor i).val; omega
    rcases lt_or_gt_of_ne a with lo|hi
    · exact (orientation_cyclic (p j) (p i) (p (successor i))) ▸ turns j i (successor i) lo small
    · apply turns i (successor i) j small
      change (successor i).val<j.val
      omega
  · have last : successor i=0 := by simp [successor,h]
    rw [last]
    have z : 0<j.val := Nat.pos_of_ne_zero (fun e => js (last ▸ Fin.ext (by simpa using e)))
    have ji : j < i := by change j.val < i.val; omega
    rw [orientation_cyclic]
    exact turns 0 j i (show (0 : Fin n).val<j.val by simpa using z) ji

theorem edge_side {n : ℕ} [NeZero n] (size : 2≤n) {p : Fin n→Pt} (turns : PositiveTurns p)
    (i : Fin n) {x : Pt} (inside : x∈convexHull ℝ (Set.range p)) :
    0≤planarOrientation (p i) (p (successor i)) x := by
  apply hull_on_left _ inside
  rintro _ ⟨j,rfl⟩
  by_cases e : j=i
  · simp [e]
  by_cases s : j=successor i
  · simp [s]
  exact (edge_orientation size turns i j e s).le

private theorem crosses {n : ℕ} [NeZero n] (s : Fin n → ℝ) (nz : ∀i,s i≠0)
    (pos : ∃i,0<s i) (neg : ∃i,s i<0) : ∃i,s i<0 ∧ 0<s (successor i) := by
  by_cases positive : 0<s 0
  · let S := univ.filter (fun i => s i<0)
    obtain ⟨j,old⟩ := neg
    have non : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,old⟩⟩
    let i := S.max' non
    have h : s i<0 := (mem_filter.mp (max'_mem S non)).2
    refine ⟨i,h,?_⟩
    unfold successor
    split
    · rename_i h'
      by_contra! bad
      have e : (⟨i.val+1,h'⟩:Fin n)∈S :=
        mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne bad (nz _)⟩
      have le : (⟨i.val+1,h'⟩:Fin n) ≤ i := le_max' _ _ e
      change i.val+1 ≤ i.val at le
      omega
    · exact positive
  · let S := univ.filter (fun i => 0<s i)
    obtain ⟨j,old⟩ := pos
    have non : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,old⟩⟩
    let i := S.min' non
    have h : 0<s i := (mem_filter.mp (min'_mem S non)).2
    have iv : 0 < i.val := by
      by_contra! bad
      have eq : i=0 := Fin.ext (by change i.val=0; omega)
      exact positive (eq ▸ h)
    let k : Fin n := ⟨i.val-1,by omega⟩
    have ki : k.val+1=i.val := by dsimp [k]; omega
    have sk : successor k=i := by apply Fin.ext; simp [successor,show k.val+1<n from ki ▸ i.isLt,ki]
    refine ⟨k,?_,sk ▸ h⟩
    by_contra! bad
    have good : k∈S := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne bad (nz k).symm⟩
    have le : i ≤ k := min'_le _ _ good
    change i.val≤k.val at le
    omega

/-- The open positive angular sector from a to b as viewed from d. -/
def InCone (d a b x : Pt) : Prop := 0<planarOrientation d a x ∧ 0<planarOrientation d x b

/-- The rays from an interior point to the successive vertices cover every
ambient ray in general position, including rays to outer layers. -/
theorem fan_ray {n : ℕ} [NeZero n] {p : Fin n ↪ Pt}
    {V : Finset Pt} (gp : GeneralPosition V) (pv : ∀i,p i∈V) {d x : Pt}
    (dv : d∈V) (xv : x∈V) (dx : d≠x) (db : ∀i,d≠p i) (xb : ∀i,x≠p i)
    (dH : d∈convexHull ℝ (Set.range p)) : ∃i,InCone d (p i) (p (successor i)) x := by
  let s (i : Fin n) := planarOrientation d x (p i)
  have nz (i) : s i≠0 := orientation_nonzero gp dv xv (pv i) dx (db i) (xb i)
  have sides (G : Pt →ᵃ[ℝ] ℝ) (zero : G d=0) (none : ∀i,G (p i)≠0) : ∃i,0<G (p i) := by
    by_contra! small
    have sub : Set.range p ⊆ G ⁻¹' Set.Iio 0 := by
      rintro _ ⟨i,rfl⟩
      exact lt_of_le_of_ne (small i) (none i)
    exact (show G d<0 from convexHull_min sub ((convex_Iio _).affine_preimage G) dH).ne zero
  obtain ⟨i,low,hi⟩ := crosses s nz
    (by simpa [s] using sides (orientationHeight d x) (by simp) (by simpa using nz))
    (by simpa [s] using sides (-(orientationHeight d x)) (by simp) (by simpa using nz))
  exact ⟨i,by rw [orientation_swap]; exact neg_pos.mpr low,hi⟩

/-- The triangles from an interior configuration point d through the
successive boundary edges cover all other interior configuration points. -/
theorem fan_triangle {n : ℕ} [NeZero n] (size : 2≤n) {p : Fin n ↪ Pt} (turns : PositiveTurns p)
    {V : Finset Pt} (gp : GeneralPosition V) (pv : ∀i,p i∈V) {d x : Pt}
    (dv : d∈V) (xv : x∈V) (dx : d≠x) (db : ∀i,d≠p i) (xb : ∀i,x≠p i)
    (dH : d∈convexHull ℝ (Set.range p)) (xH : x∈convexHull ℝ (Set.range p)) :
    ∃i,x∈convexHull ℝ ({d,p i,p (successor i)}:Set Pt) := by
  obtain ⟨i,low,hi⟩ := fan_ray gp pv dv xv dx db xb dH
  have nonneg := edge_side size turns i dH
  have ne := orientation_nonzero gp (pv i) (pv (successor i)) dv
    (p.injective.ne (successor_ne size i).symm) (db i).symm (db _).symm
  have area : 0<planarOrientation d (p i) (p (successor i)) :=
    (orientation_cyclic d (p i) (p (successor i))).symm ▸ lt_of_le_of_ne nonneg ne.symm
  refine ⟨i,(mem_triangle_iff_sides area).mpr ⟨low.le,edge_side size turns i xH,?_⟩⟩
  rw [orientation_cyclic]
  exact hi.le

end
end ConvexHoles.Hexagon
