import ConvexHoles.GeneralPosition
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Embedding

namespace ConvexHoles
open Finset
noncomputable section
open scoped Classical

def holes {d : ℕ} (V : Finset (Space d)) (l : ℕ) := V.powerset.filter (fun A => A.card=l ∧ IsHole V A)

@[simp] theorem mem_holes {d l : ℕ} {V A : Finset (Space d)} :
    A ∈ holes V l ↔ A.card=l ∧ IsHole V A := by
  simp only [holes,mem_filter,mem_powerset]
  exact ⟨And.right, fun h => ⟨h.2.1,h⟩⟩

def leastHoleCount (d l n : ℕ) := sInf {k | ∃ V : Finset (Space d), V.card=n ∧ GeneralPosition V ∧ (holes V l).card=k}

theorem leastHoleCount_le {d : ℕ} (l : ℕ) {V : Finset (Space d)} (gp : GeneralPosition V) :
    leastHoleCount d l V.card ≤ (holes V l).card := Nat.sInf_le ⟨V,rfl,gp,rfl⟩

theorem leastHoleCount_attained {d : ℕ} (hd : 0<d) (l n : ℕ) :
    ∃ V : Finset (Space d), V.card=n ∧ GeneralPosition V ∧ (holes V l).card=leastHoleCount d l n := by
  let S : Set ℕ := {k | ∃ V : Finset (Space d), V.card=n ∧ GeneralPosition V ∧ (holes V l).card=k}
  change sInf S ∈ S
  apply Nat.sInf_mem
  obtain ⟨g,gp,_⟩ := general_position_approximation hd (fun _ : Fin n => 0) (by norm_num : (0:ℝ)<1)
  exact ⟨_,univ.map g,by simp,gp,rfl⟩

theorem generalPosition_subset {d : ℕ} {W V : Finset (Space d)} (gp : GeneralPosition V)
    (sub : W ⊆ V) : GeneralPosition W := by
  intro s small
  exact (card_le_card (filter_subset_filter _ sub)).trans (gp s small)

/-- A generic linear functional strictly orders the finite point set. -/
theorem separating_functional {d : ℕ} (V : Finset (Space d)) :
    ∃ f : Module.Dual ℝ (Space d), Set.InjOn f (V : Set (Space d)) := by
  let I := {p : ↥V × ↥V // p.1 ≠ p.2}
  let v (p : I) := p.val.1.val - p.val.2.val
  have nz (p : I) : v p ≠ 0 := sub_ne_zero.mpr (fun h => p.property (Subtype.ext h))
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℝ) v nz
  refine ⟨f,?_⟩
  intro x hx y hy eq
  by_contra diff
  let pair : I := ⟨(⟨x,hx⟩,⟨y,hy⟩), fun h => diff (congrArg Subtype.val h)⟩
  exact hf pair (by change f (x-y)=0; rw [map_sub,eq,sub_self])

/-- Points on the other side of a strict separating hyperplane cannot
interfere with a hole in the selected half. -/
theorem holes_of_separation {d : ℕ} {V W : Finset (Space d)} (sub : W ⊆ V)
    (f : Module.Dual ℝ (Space d)) (sep : ∀ x∈W, ∀ z∈V, z∉W → f x < f z) (l : ℕ) :
    holes W l ⊆ holes V l := by
  intro A hA
  obtain ⟨sz,aw,conv,empty⟩ := mem_holes.mp hA
  refine mem_holes.mpr ⟨sz,aw.trans sub,conv,Set.disjoint_left.mpr ?_⟩
  intro z zv zi
  by_cases zw : z∈W
  · exact Set.disjoint_left.mp empty zw zi
  have ht : (A:Set (Space d)) ⊆ {x | f x < f z} := fun x hx => sep x (aw hx) z zv zw
  have hull := convexHull_min ht (convex_halfSpace_lt f.isLinear (f z))
  exact lt_irrefl (f z) (hull (interior_subset zi))

/-- Cut off k points in the order of a generic linear functional. Holes on
each side survive in the ambient configuration. -/
theorem cut_holes {d : ℕ} (V : Finset (Space d)) (k : ℕ) (hk : k≤V.card) :
    ∃ W ⊆ V, W.card=k ∧ ∀ l : ℕ, holes W l ⊆ holes V l ∧ holes (V\W) l ⊆ holes V l := by
  obtain ⟨f,inj⟩ := separating_functional V
  let vals := V.image f
  let ord := vals.orderIsoOfFin (card_image_of_injOn inj)
  let eval : ↥V → ↥vals := fun x => ⟨f x.val,mem_image_of_mem _ x.property⟩
  have bij : Function.Bijective eval := by
    refine ⟨fun x y eq => Subtype.ext (inj x.property y.property (congrArg Subtype.val eq)),?_⟩
    intro y
    obtain ⟨x,hx,eq⟩ := mem_image.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let rank := (Equiv.ofBijective eval bij).trans ord.symm.toEquiv
  let e := (Fin.castLEEmb hk).trans (rank.symm.toEmbedding.trans (Function.Embedding.subtype (·∈V)))
  let W := univ.map e
  have rank_lt {x y : ↥V} (h : rank x < rank y) : f x.val < f y.val := ord.symm.lt_iff_lt.mp h
  have where_ (x : ↥V) : x.val ∈ W ↔ (rank x).val<k := by
    constructor
    · intro mem
      obtain ⟨i,_,eq⟩ := mem_map.mp mem
      have id : rank.symm (Fin.castLE hk i) = x := Subtype.ext eq
      rw [←id, Equiv.apply_symm_apply]
      exact i.isLt
    · intro low
      let i : Fin k := ⟨(rank x).val,low⟩
      have eq : Fin.castLE hk i = rank x := Fin.ext rfl
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val (by rw [eq,Equiv.symm_apply_apply] : rank.symm (Fin.castLE hk i)=x)⟩
  have sub : W⊆V := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (rank.symm (Fin.castLE hk i)).property
  have sep x (hx : x∈W) z (hz : z∈V) (out : z∉W) : f x < f z := by
    have left := (where_ ⟨x,sub hx⟩).mp hx
    have right := mt (where_ ⟨z,hz⟩).mpr out
    exact rank_lt (show (rank ⟨x,sub hx⟩).val < (rank ⟨z,hz⟩).val by omega)
  refine ⟨W,sub,by simp [W],?_⟩
  intro l
  refine ⟨holes_of_separation sub f sep l, holes_of_separation sdiff_subset (-f) ?_ l⟩
  intro x hx z hz out
  obtain ⟨xin,xout⟩ := mem_sdiff.mp hx
  have zw : z∈W := by by_contra no; exact out (mem_sdiff.mpr ⟨hz,no⟩)
  exact neg_lt_neg (sep z zw x xin xout)

theorem leastHoleCount_le_of_le {d : ℕ} (l : ℕ) {V : Finset (Space d)}
    (gp : GeneralPosition V) {k : ℕ} (hk : k≤V.card) :
    leastHoleCount d l k ≤ (holes V l).card := by
  obtain ⟨W,sub,sz,inside⟩ := cut_holes V k hk
  rw [←sz]
  exact (leastHoleCount_le l (generalPosition_subset gp sub)).trans (card_le_card (inside l).1)

end
end ConvexHoles
