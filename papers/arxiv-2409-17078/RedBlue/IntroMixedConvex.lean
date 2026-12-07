import RedBlue.Basic
import ConvexHoles.ValtrProjection

namespace RedBlue
open Finset Set ConvexHoles
open scoped Classical
noncomputable section

private theorem convex_position_clean {S A : Finset Point} (all : ConvexPosition S) (sub : A⊆S) :
    CleanIn S A := by
  intro z hz hull
  by_contra no
  apply (extreme_iff_not_in_erase hz).mp (all z hz)
  apply convexHull_mono (s := (A : Set Point)) _ hull
  intro x hx
  exact Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ hx), sub hx⟩

/-- In convex position each choice of two red vertices and one blue
vertex is an empty triangle, with no multiplicity. -/
theorem convex_rrb_count {R B : Finset Point} (dis : Disjoint R B) (all : ConvexPosition (R∪B)) :
    (triangles R B univ).card = R.card.choose 2 * B.card := by
  let D := (R.powersetCard 2) ×ˢ B
  let tri (p : Finset Point × Point) := insert p.2 p.1
  have colors {p} (h : p∈D) : tri p ∩ R = p.1 ∧ tri p ∩ B = {p.2} := by
    obtain ⟨r,b⟩ := mem_product.mp h
    have sub : p.1⊆R := (mem_powersetCard.mp r).1
    have br : p.2∉R := fun rb => Finset.disjoint_left.mp dis rb b
    have empty : p.1∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (dis.mono_left sub)
    exact ⟨by dsimp only [tri]; rw [Finset.insert_inter_of_notMem br,Finset.inter_eq_left.mpr sub],
      by dsimp only [tri]; rw [Finset.insert_inter_of_mem b,empty]; rfl⟩
  have sets : D.image tri = triangles R B univ := by
    ext A
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨r,b⟩ := mem_product.mp hp
      obtain ⟨sub,two⟩ := mem_powersetCard.mp r
      have fresh : p.2∉p.1 := fun mem => Finset.disjoint_left.mp dis (sub mem) b
      have subset : tri p ⊆ R∪B := by
        intro z hz
        rcases mem_insert.mp hz with e|a
        · exact e ▸ mem_union_right _ b
        · exact mem_union_left _ (sub a)
      exact mem_triangles.mpr ⟨⟨subset,by dsimp only [tri]; rw [card_insert_of_notMem fresh,two]⟩,
        Set.subset_univ _,by rw [(colors hp).1,two],by simp [(colors hp).2],convex_position_clean all subset⟩
    · intro h
      obtain ⟨⟨sub,_⟩,_,red,blue,_⟩ := mem_triangles.mp h
      obtain ⟨b,eq⟩ := Finset.card_eq_one.mp blue
      have bb : b∈A∩B := eq ▸ mem_singleton_self b
      refine mem_image.mpr ⟨(A∩R,b),mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨inter_subset_right,red⟩,(Finset.mem_inter.mp bb).2⟩,?_⟩
      ext x
      change x∈insert b (A∩R) ↔ x∈A
      constructor
      · intro m
        rcases mem_insert.mp m with rfl|m
        · exact (Finset.mem_inter.mp bb).1
        · exact (Finset.mem_inter.mp m).1
      · intro m
        rcases mem_union.mp (sub m) with r|bl
        · exact mem_insert_of_mem (Finset.mem_inter.mpr ⟨m,r⟩)
        · have one : x∈A∩B := Finset.mem_inter.mpr ⟨m,bl⟩
          exact mem_insert.mpr (Or.inl (mem_singleton.mp (eq ▸ one)))
  have inj : InjOn tri (D:Set _) := by
    intro p hp q hq h
    apply Prod.ext
    · exact (colors hp).1.symm.trans ((congrArg (fun a => a∩R) h).trans (colors hq).1)
    · exact Finset.singleton_injective ((colors hp).2.symm.trans ((congrArg (fun a => a∩B) h).trans (colors hq).2))
  rw [←sets,card_image_of_injOn inj]
  simp [D,card_powersetCard]

/-- An individual balanced configuration can have a cubic mixed triangle
count. This distinguishes the extremal upper bound from a pointwise bound. -/
theorem balanced_convex_mixed_count (n : ℕ) :
    ∃ R B : Finset Point, R.card=n ∧ B.card=n ∧ Disjoint R B ∧ GeneralPosition (R∪B) ∧
      (triangles R B univ).card + (triangles B R univ).card = n^2*(n-1) := by
  obtain ⟨N,find⟩ := large_convex_subset (d:=2) (by decide) (n+n)
  obtain ⟨V,hv,gp,_⟩ := leastHoleCount_attained (d:=2) (by decide) 3 N
  obtain ⟨S,hS,hs,all⟩ := find V hv.ge gp
  obtain ⟨R,sub,hr⟩ := Finset.exists_subset_card_eq (s:=S) (n:=n) (by omega)
  let B := S \ R
  have union : R∪B=S := Finset.union_sdiff_of_subset sub
  have hb : B.card=n := by dsimp only [B]; rw [card_sdiff_of_subset sub,hs,hr]; omega
  have dis : Disjoint R B := Finset.disjoint_left.mpr (fun _ r b => (Finset.mem_sdiff.mp b).2 r)
  have cp : ConvexPosition (R∪B) := union ▸ all
  have cp' : ConvexPosition (B∪R) := Finset.union_comm R B ▸ cp
  refine ⟨R,B,hr,hb,dis,union ▸ generalPosition_subset gp hS,?_⟩
  rw [convex_rrb_count dis cp,convex_rrb_count dis.symm cp',hr,hb]
  have mult : n.choose 2*2=n*(n-1) := by simpa using Nat.choose_succ_right_eq n 1
  calc n.choose 2*n+n.choose 2*n = (n.choose 2*2)*n := by ring
       _ = _ := by rw [mult]; ring


theorem no_pointwise_quadratic_bound (K N : ℕ) :
    ∃ n, N ≤ n ∧ ∃ R B : Finset Point, R.card = n ∧ B.card = n ∧
      Disjoint R B ∧ GeneralPosition (R∪B) ∧
      K*n^2 < (triangles R B univ).card + (triangles B R univ).card := by
  let n := max K N + 2
  obtain ⟨R,B,hr,hb,dis,gp,cubic⟩ := balanced_convex_mixed_count n
  refine ⟨n, by dsimp [n]; omega, R,B,hr,hb,dis,gp,?_⟩
  rw [cubic,Nat.mul_comm K]
  exact Nat.mul_lt_mul_of_pos_left (by dsimp [n]; omega) (pow_pos (by dsimp [n]; omega) _)

/-- A pointwise O(n²) reading of the second observation on page 2. -/
def pointwiseMixedUpper : Prop := ∃ K N : ℕ, ∀ n ≥ N, ∀ R B : Finset Point,
  R.card = n → B.card = n → Disjoint R B → GeneralPosition (R∪B) →
    (triangles R B univ).card + (triangles B R univ).card ≤ K*n^2

theorem not_pointwiseMixedUpper : ¬ pointwiseMixedUpper := by
  rintro ⟨K, N, bound⟩
  obtain ⟨n, large, R, B, red, blue, dis, gp, exceeds⟩ := no_pointwise_quadratic_bound K N
  exact exceeds.not_ge (bound n large R B red blue dis gp)

end
end RedBlue
