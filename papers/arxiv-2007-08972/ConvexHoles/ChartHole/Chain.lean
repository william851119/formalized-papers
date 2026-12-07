import ConvexHoles.ChartHole.Common
import ConvexHoles.PerspectiveHull

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chartTurn (X Z : E →L[ℝ] ℝ) (a b q : E) : ℝ :=
  (X b-X a)*(Z q-Z a) - (Z b-Z a)*(X q-X a)

private def edgeForm (X Z : E →L[ℝ] ℝ) (a b : E) : E →L[ℝ] ℝ :=
  (X b-X a) • Z - (Z b-Z a) • X

private theorem form_turn (X Z : E →L[ℝ] ℝ) (a b q : E) :
    edgeForm X Z a b q - edgeForm X Z a b a = chartTurn X Z a b q := by
  simp [edgeForm,chartTurn]; ring

private theorem rotate_turn (X Z : E →L[ℝ] ℝ) (a b q : E) :
    chartTurn X Z a b q = chartTurn X Z b q a := by
  unfold chartTurn
  ring

private theorem pair_turn {k : ℕ} {X Z : E →L[ℝ] ℝ} {p : Fin k → E}
    (turn : ∀ i j l, i < j → j < l → 0 < chartTurn X Z (p i) (p j) (p l))
    {i j : Fin k} (next : j.val=i.val+1) (l : Fin k) (li : l≠i) (lj : l≠j) :
    0 < chartTurn X Z (p i) (p j) (p l) := by
  have ij : i < j := by omega
  by_cases jl : j < l
  · exact turn _ _ _ ij jl
  have lt : l < i := by
    have h1 : l.val ≠ i.val := fun h => li (Fin.ext h)
    have h2 : l.val ≠ j.val := fun h => lj (Fin.ext h)
    omega
  rw [←rotate_turn X Z (p l) (p i) (p j)]
  exact turn _ _ _ lt ij

private theorem form_nonneg {k : ℕ} {X Z : E →L[ℝ] ℝ} {p : Fin k → E}
    (turn : ∀ i j l, i < j → j < l → 0 < chartTurn X Z (p i) (p j) (p l))
    {i j : Fin k} (next : j.val=i.val+1) (l : Fin k) :
    edgeForm X Z (p i) (p j) (p i) ≤ edgeForm X Z (p i) (p j) (p l) := by
  apply sub_nonneg.mp
  rw [form_turn]
  by_cases li : l=i
  · simp [li,chartTurn]
  by_cases lj : l=j
  · simp [lj,chartTurn,mul_comm]
  exact (pair_turn turn next l li lj).le

private theorem hull_exposed {T : Finset E} (q : E) (f : E →L[ℝ] ℝ)
    (strict : ∀ z ∈ T, z ≠ q → f q < f z) (y : E) (hy : y ∈ convexHull ℝ (T : Set E))
    (small : f y ≤ f q) : y = q := by
  let D : Set E := {z | z=q ∨ f q<f z}
  have cv : Convex ℝ D := by
    apply convex_iff_openSegment_subset.mpr
    intro a ha b hb z hz
    obtain ⟨u,v,hu,hv,sum,rfl⟩ := hz
    change _=q ∨ f q < _
    have balance : u*f q+v*f q=f q := by rw [←add_mul,sum,one_mul]
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · left; rw [←add_smul,sum,one_smul]
    all_goals right; simp only [map_add,map_smul,smul_eq_mul]
    all_goals
      first
      | nlinarith only [balance,mul_pos hu (sub_pos.mpr ha),mul_pos hv (sub_pos.mpr hb)]
      | nlinarith only [balance,mul_pos hu (sub_pos.mpr ha)]
      | nlinarith only [balance,mul_pos hv (sub_pos.mpr hb)]
  have sub : (T : Set E) ⊆ D := fun p hp => (eq_or_ne p q).imp_right (strict p hp)
  exact (convexHull_min sub cv hy).resolve_right (not_lt.mpr small)

private theorem column_support {k : ℕ} {X Z : E →L[ℝ] ℝ} {p : Fin k → E}
    (mono : StrictMono (fun i => X (p i)))
    (turn : ∀ i j l, i < j → j < l → 0 < chartTurn X Z (p i) (p j) (p l))
    (i : Fin k) : ∃ f : E →L[ℝ] ℝ,
      (∀ j, j ≠ i → f (p i) < f (p j)) ∧
      ∀ s : E, X s = X (p i) → Z s ≤ Z (p i) → f s ≤ f (p i) := by
  by_cases first : i.val=0
  · refine ⟨X,fun j ne_ => mono (show i<j by
      have := (fun h : j.val=i.val => ne_ (Fin.ext h))
      omega),fun _ h _ => h.le⟩
  by_cases last : i.val+1=k
  · refine ⟨-X,fun j ne_ => ?_,fun _ h _ => by simp [h]⟩
    have ji : j < i := by
      have := (fun h : j.val=i.val => ne_ (Fin.ext h))
      omega
    exact neg_lt_neg (mono ji)
  let a : Fin k := ⟨i.val-1,by omega⟩
  let b : Fin k := ⟨i.val+1,by omega⟩
  have ai : i.val=a.val+1 := by dsimp [a]; omega
  have ib : b.val=i.val+1 := rfl
  have ai' : a < i := by omega
  have ib' : i < b := by omega
  let L := edgeForm X Z (p a) (p i)
  let R := edgeForm X Z (p i) (p b)
  have tie : L (p i)=L (p a) := by
    apply sub_eq_zero.mp
    rw [show L (p i)-L (p a) = chartTurn X Z (p a) (p i) (p i) from form_turn ..]
    simp [chartTurn,mul_comm]
  refine ⟨L+R,?_,?_⟩
  · intro j ji
    change L (p i)+R (p i) < L (p j)+R (p j)
    rw [tie]
    have lpos := form_nonneg turn ai j
    have rpos := form_nonneg turn ib j
    by_cases ja : j=a
    · have jb : j≠b := by rw [ja]; exact ne_of_lt (ai'.trans ib')
      have strict := pair_turn turn ib j ji jb
      rw [←form_turn] at strict
      exact add_lt_add_of_le_of_lt lpos (sub_pos.mp strict)
    · have strict := pair_turn turn ai j ja ji
      rw [←form_turn] at strict
      exact add_lt_add_of_lt_of_le (sub_pos.mp strict) rpos
  · intro s hx hz
    change L s+R s ≤ L (p i)+R (p i)
    have le (a b : E) (ord : X a < X b) : edgeForm X Z a b s ≤ edgeForm X Z a b (p i) := by
      simp [edgeForm,hx]
      exact mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ord.le)
    exact add_le_add (le _ _ (mono ai')) (le _ _ (mono ib'))

/-- A strictly convex chain with empty strips below each edge is a clean hole
in the original ambient space, including when two points project to the same column. -/
theorem chain_clean_hole [DecidableEq E] {k : ℕ} (X Z : E →L[ℝ] ℝ) (p : Fin k → E) (S : Finset E)
    (hk : 0 < k) (sub : ∀ i, p i ∈ S) (mono : StrictMono (fun i => X (p i)))
    (turn : ∀ i j l, i < j → j < l → 0 < chartTurn X Z (p i) (p j) (p l))
    (gap : ∀ i j : Fin k, j.val=i.val+1 → ∀ s ∈ S, X (p i)<X s → X s<X (p j) →
      chartTurn X Z (p i) (p j) s < 0)
    (top : ∀ i, ∀ s ∈ S, X s=X (p i) → Z s≤Z (p i)) : CleanHole S (univ.image p) := by
  let T : Finset E := Finset.univ.image p
  have mem (i : Fin k) : p i ∈ T := Finset.mem_image_of_mem p (Finset.mem_univ i)
  have strict (i : Fin k) (f : E →L[ℝ] ℝ) (sep : ∀ j, j ≠ i → f (p i) < f (p j)) :
      ∀ z ∈ T, z ≠ p i → f (p i)<f z := by
    intro z hz ne_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact sep j (fun eq => ne_ (congrArg p eq))
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact sub i
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨f,sep,_⟩ := column_support mono turn i
    apply (extreme_iff_not_in_erase (mem i)).mpr
    intro h
    have ss : (T.erase (p i) : Set E) ⊆ f ⁻¹' Ioi (f (p i)) := fun z hz =>
      strict i f sep z (mem_erase.mp hz).2 (mem_erase.mp hz).1
    exact lt_irrefl (f (p i)) (convexHull_min ss ((convex_Ioi _).linear_preimage f.toLinearMap) h)
  · intro s hs hull
    by_cases eqcol : ∃ i, X s=X (p i)
    · obtain ⟨i,eq⟩ := eqcol
      obtain ⟨f,sep,bnd⟩ := column_support mono turn i
      have val := hull_exposed (p i) f (strict i f sep) s hull (bnd s eq (top i s hs eq))
      exact val ▸ mem i
    have necol (i) : X s ≠ X (p i) := fun h => eqcol ⟨i,h⟩
    let fst : Fin k := ⟨0,hk⟩
    let lst : Fin k := ⟨k-1,by omega⟩
    have box : (T : Set E) ⊆ X ⁻¹' Icc (X (p fst)) (X (p lst)) := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact ⟨mono.monotone (show fst ≤ i from Nat.zero_le _),
        mono.monotone (show i ≤ lst by change i.val ≤ k-1; omega)⟩
    obtain ⟨lo,hi⟩ := convexHull_min box ((convex_Icc ..).linear_preimage X.toLinearMap) hull
    let U := Finset.univ.filter (fun i : Fin k => X (p i)<X s)
    have fn : fst∈U := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne lo (Ne.symm (necol fst))⟩
    let i := U.max' ⟨fst,fn⟩
    have iu : i∈U := max'_mem ..
    have xi := (mem_filter.mp iu).2
    have il : i < lst := by
      by_contra! h
      exact (not_lt_of_ge (le_trans hi (mono.monotone h))) xi
    let j : Fin k := ⟨i.val+1,by omega⟩
    have next : j.val=i.val+1 := rfl
    have xj : X s < X (p j) := by
      by_contra! h
      have ju : j∈U := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne h (Ne.symm (necol j))⟩
      have ji : j ≤ i := le_max' _ _ ju
      omega
    let f := edgeForm X Z (p i) (p j)
    have ss : (T : Set E) ⊆ f ⁻¹' Ici (f (p i)) := by
      intro z hz
      obtain ⟨l,_,rfl⟩ := mem_image.mp hz
      exact form_nonneg turn next l
    have hle := convexHull_min ss ((convex_Ici _).linear_preimage f.toLinearMap) hull
    have hlt := gap i j next s hs xi xj
    rw [←form_turn] at hlt
    exact (not_lt_of_ge hle (sub_neg.mp hlt)).elim

end
end ConvexHoles
