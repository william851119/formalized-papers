import AlmostNets.Basic

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

private def nextPoint (T : Finset ℝ) (a : ℝ) : ℝ :=
  if h : (T.filter (a<·)).Nonempty then (T.filter (a<·)).min' h else a

private theorem nextPoint_spec (T : Finset ℝ) (a : ℝ) (h : ∃ t∈T,a<t) :
    a<nextPoint T a ∧ ∀ t∈T,a<t → nextPoint T a≤t := by
  obtain ⟨z,hz,az⟩ := h
  have ne : (T.filter (a<·)).Nonempty := ⟨z,mem_filter.mpr ⟨hz,az⟩⟩
  rw [nextPoint,dif_pos ne]
  exact ⟨(mem_filter.mp (min'_mem _ ne)).2,fun t ht at' ↦ min'_le _ _ (mem_filter.mpr ⟨ht,at'⟩)⟩

private theorem distinct_right {I : Type*} [Fintype I] (x : I → ℝ) (T : Finset ℝ)
    (upper : ∀ i, ∃ t∈T,x i<t) :
    ∃ y : I → ℝ, Function.Injective y ∧ ∀ i, x i<y i ∧ ∀ t∈T,x i<t → y i<t := by
  let S := T ∪ univ.image x
  let hi a := nextPoint S a
  let tag (i : I) : ℝ := (((Fintype.equivFin I i).val:ℝ)+1)/((Fintype.card I:ℝ)+1)
  have spec i := nextPoint_spec S (x i) (by obtain ⟨z,mem,gt⟩ := upper i; exact ⟨z,mem_union_left _ mem,gt⟩)
  have tagPos i : 0<tag i := by dsimp [tag]; positivity
  have tagLt i : tag i<1 := by
    dsimp [tag]
    apply (div_lt_one (by positivity)).mpr
    exact_mod_cast (Nat.add_lt_add_right (Fintype.equivFin I i).isLt 1)
  let y i := x i+(hi (x i)-x i)*tag i
  have bounds i : x i<y i ∧ y i<hi (x i) := by
    have a : 0<hi (x i)-x i := sub_pos.mpr (spec i).1
    dsimp only [y]
    constructor
    · linarith only [mul_pos a (tagPos i)]
    · nlinarith only [mul_pos a (sub_pos.mpr (tagLt i))]
  have before i j (h : x i<x j) : y i<y j :=
    ((bounds i).2.trans_le ((spec i).2 _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))) h)).trans (bounds j).1
  refine ⟨y,?_,fun i ↦ ⟨(bounds i).1,fun t ht h ↦ (bounds i).2.trans_le ((spec i).2 _ (mem_union_left _ ht) h)⟩⟩
  intro i j h
  have eq : x i=x j := by
    rcases lt_trichotomy (x i) (x j) with l | e | r
    · exact ((before i j l).ne h).elim
    · exact e
    · exact ((before j i r).ne h.symm).elim
  change x i+(hi (x i)-x i)*tag i=x j+(hi (x j)-x j)*tag j at h
  rw [eq] at h
  have e := mul_left_cancel₀ (sub_ne_zero.mpr (spec j).1.ne') (add_left_cancel h)
  have denom : (Fintype.card I:ℝ)+1≠0 := by positivity
  have tagEq := (div_left_inj' denom).mp e
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  exact_mod_cast add_right_cancel tagEq

def endpoints (q n : ℕ) : Finset ℝ :=
  (range (n+1)).biUnion (fun k ↦ (range (q^k+1)).image (fun a : ℕ ↦ (a:ℝ)/(q:ℝ)^k))

/-- Split all repetitions of a finite configuration into distinct points.
Every basic box of level at most n retains its original multiplicity. -/
theorem perturb_small {I : Type*} [Fintype I] {d q n : ℕ} (hd : 0<d)
    (x : I → Point d) (cube : ∀ i, HalfOpenCube (x i)) (δ : ℝ) (positive : 0<δ) :
    ∃ y : I ↪ Point d, (∀ i, HalfOpenCube (y i)) ∧
      (∀ i a, |y i a-x i a|<δ) ∧
      ∀ (B : BasicBox q d), B.level≤n → ∀ i, y i∈B.carrier ↔ x i∈B.carrier := by
  let j : Fin d := ⟨0,hd⟩
  have one : (1:ℝ)∈endpoints q n := mem_biUnion.mpr ⟨0,by simp,mem_image.mpr ⟨1,by simp,by simp⟩⟩
  let T := endpoints q n ∪ univ.image (fun i ↦ x i j+δ)
  obtain ⟨v,vinj,near⟩ := distinct_right (fun i ↦ x i j) T
    (fun i ↦ ⟨1,mem_union_left _ one,(cube i j).2⟩)
  have hv (i : I) : x i j<v i ∧ ∀ t∈endpoints q n,x i j<t → v i<t :=
    ⟨(near i).1,fun t ht ↦ (near i).2 t (mem_union_left _ ht)⟩
  let y (i : I) : Point d := Function.update (x i) j (v i)
  have atj i : y i j=v i := by simp [y]
  have off i a (h : a≠j) : y i a=x i a := by simp [y,Function.update_of_ne h]
  refine ⟨⟨y,fun i k h ↦ vinj (by simpa only [atj] using congrFun h j)⟩,?_,?_,?_⟩
  · intro i a
    change y i a ∈ _
    by_cases eq : a=j
    · subst a; rw [atj]; exact ⟨(cube i j).1.trans (hv i).1.le,(hv i).2 1 one (cube i j).2⟩
    · rw [off _ _ eq]; exact cube i a
  · intro i a
    change |y i a-x i a|<δ
    by_cases eq : a=j
    · subst a
      rw [atj,abs_of_pos (sub_pos.mpr (hv i).1)]
      exact sub_lt_iff_lt_add'.mpr ((near i).2 _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))) (by linarith))
    · simpa [off i a eq] using positive
  · intro B level i
    have dep : B.depth j≤n := (single_le_sum (f:=B.depth) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans level
    have endpoint (a : ℕ) (ha : a≤q^B.depth j) : (a:ℝ)/(q:ℝ)^(B.depth j)∈endpoints q n :=
      mem_biUnion.mpr ⟨_,mem_range.mpr (by omega),mem_image.mpr ⟨a,mem_range.mpr (by omega),rfl⟩⟩
    have lo := endpoint (B.address j).val (B.address j).isLt.le
    have top := endpoint ((B.address j).val+1) (B.address j).isLt
    push_cast at top
    have test (t : ℝ) (mem : t∈endpoints q n) : v i<t ↔ x i j<t :=
      ⟨fun h ↦ (hv i).1.trans h,(hv i).2 t mem⟩
    have lower := not_congr (test _ lo)
    simp only [not_lt] at lower
    suffices eq : ∀ a, (y i a ∈ Set.Ico ((B.address a:ℝ)/(q:ℝ)^B.depth a)
        (((B.address a:ℝ)+1)/(q:ℝ)^B.depth a)) ↔
        x i a ∈ Set.Ico ((B.address a:ℝ)/(q:ℝ)^B.depth a) (((B.address a:ℝ)+1)/(q:ℝ)^B.depth a) from forall_congr' eq
    intro a
    by_cases e : a=j
    · subst a
      rw [atj]
      exact and_congr lower (test _ top)
    · rw [off _ _ e]

theorem perturb {I : Type*} [Fintype I] {d q n : ℕ} (hd : 0<d) (_hq : 2≤q)
    (x : I → Point d) (cube : ∀ i, HalfOpenCube (x i)) :
    ∃ y : I ↪ Point d, (∀ i, HalfOpenCube (y i)) ∧
      ∀ (B : BasicBox q d), B.level≤n → ∀ i, y i∈B.carrier ↔ x i∈B.carrier := by
  obtain ⟨y,hc,_,preserves⟩ := perturb_small (q:=q) (n:=n) hd x cube 1 zero_lt_one
  exact ⟨y,hc,preserves⟩

end
end AlmostNets
