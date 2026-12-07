import ConvexHoles.OrderLevel
import ConvexHoles.HoleCount
import Mathlib.Topology.Order.IntermediateValue

namespace ConvexHoles
open Finset Set
open scoped Classical Topology
noncomputable section

theorem regularThreshold {ι : Type*} (S : Finset ι) (f : ι→ℝ) (z : ℝ) :
    ∃ b : ℝ, (∀x∈S, f x≠b) ∧ ∀x∈S, f x<b ↔ f x≤z := by
  let U := (S.image f).filter (z<·)
  by_cases ne : U.Nonempty
  · let a := U.min' ne
    have za : z<a := (mem_filter.mp (U.min'_mem ne)).2
    refine ⟨(z+a)/2,?_,?_⟩
    · intro x hx eq
      have m : f x∈U := mem_filter.mpr ⟨mem_image_of_mem _ hx,by rw [eq]; linarith⟩
      have := U.min'_le _ m
      change a≤f x at this
      linarith
    · intro x hx
      constructor
      · intro low
        by_contra! hi
        have m : f x∈U := mem_filter.mpr ⟨mem_image_of_mem _ hx,hi⟩
        have := U.min'_le _ m
        change a≤f x at this
        linarith
      · intro low
        linarith
  · have all (x) (hx : x∈S) : f x≤z := le_of_not_gt fun hi =>
      ne ⟨f x,mem_filter.mpr ⟨mem_image_of_mem _ hx,hi⟩⟩
    exact ⟨z+1,fun x hx => by have := all x hx; linarith,fun x hx => by have := all x hx; simp [this]; linarith⟩

theorem uniqueLevel_card {ι : Type*} [DecidableEq ι] (S : Finset ι) {r : ℕ} (hr : 0<r)
    (hs : r≤S.card) (f : ι→ℝ) (a : ι)
    (unique : ∀x∈S,f x=orderLevel S hr hs f → x=a) :
    (S.filter (fun x => f x≤orderLevel S hr hs f)).card=r := by
  obtain ⟨lt,ge⟩ := orderLevel_rank S hr hs f
  let T := S.filter (fun x => f x<orderLevel S hr hs f)
  have sub : S.filter (fun x => f x≤orderLevel S hr hs f) ⊆ insert a T := by
    intro x hx
    obtain ⟨xs,le⟩ := mem_filter.mp hx
    exact le.lt_or_eq.elim (fun h => mem_insert_of_mem (mem_filter.mpr ⟨xs,h⟩))
      (fun h => mem_insert.mpr (Or.inl (unique x xs h)))
  have lim := (Finset.card_le_card sub).trans (card_insert_le ..)
  change T.card<r at lt
  omega

private theorem fiber_two {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (L : Space 2 →ₗ[ℝ] ℝ) (nz : L≠0) {a b : Space 2} (ha : a∈A) (hb : b∈B) (ab : a≠b)
    (same : L a=L b) {x : Space 2} (hx : x∈A∪B) (eq : L x=L a) : x=a ∨ x=b := by
  let W := AffineSubspace.mk' a L.ker
  have rk : Module.finrank ℝ W.direction<2 := by
    rw [AffineSubspace.direction_mk']
    simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (fun top => nz (LinearMap.ker_eq_top.mp top)))
  have mem (p : Space 2) (h : L p=L a) : p∈W := by
    apply AffineSubspace.mem_mk'.mpr
    change L (p-a)=0
    rw [map_sub,h,sub_self]
  by_contra! neg
  have sub : ({x,a,b} : Finset _)⊆(A∪B).filter (·∈W) := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨hx,mem _ eq⟩
    · exact mem_filter.mpr ⟨Finset.mem_union_left _ ha,mem _ rfl⟩
    · exact mem_filter.mpr ⟨Finset.mem_union_right _ hb,mem _ same.symm⟩
  have lim := (Finset.card_le_card sub).trans (gp W rk)
  simp [neg.1,neg.2,ab] at lim
  omega

/-- Simultaneously cut off exactly r points of each of two strictly separated
colors. X is the separation coordinate and Y is any independent second
coordinate. The boundary contains no point of either input set. -/
theorem balanced_halfplane (A B : Finset (Space 2)) (gp : GeneralPosition (A∪B))
    (X Y : Space 2 →ₗ[ℝ] ℝ) (ind : ∀u v : ℝ,u • X+v • Y=0 → u=0 ∧ v=0)
    (sep : ∀a∈A,∀b∈B,X a<X b) {r : ℕ} (hr : 0<r) (ha : r≤A.card) (hb : r≤B.card) :
    ∃ L : Space 2 →ₗ[ℝ] ℝ, ∃c : ℝ,L≠0 ∧ (∀x∈A∪B,L x≠c) ∧
      (A.filter (fun x => L x<c)).card=r ∧ (B.filter (fun x => L x<c)).card=r := by
  let F (t : ℝ) : Space 2 →ₗ[ℝ] ℝ := t • X + (1-|t|) • Y
  have ct (x : Space 2) : Continuous (fun t => F t x) := by
    change Continuous (fun t : ℝ => t*(X x)+(1-|t|)*(Y x))
    fun_prop
  let level (S : Finset (Space 2)) (hs : r≤S.card) (t : ℝ) := orderLevel S hr hs (F t)
  let diff (t : ℝ) := level A ha t-level B hb t
  have con : Continuous diff := (orderLevel_continuous A hr ha (fun i t => F t i) (fun x _ => ct x)).sub
    (orderLevel_continuous B hr hb (fun i t => F t i) (fun x _ => ct x))
  have left : 0<diff (-1) := by
    obtain ⟨a,av,ae⟩ := orderLevel_mem A hr ha (F (-1))
    obtain ⟨b,bv,be⟩ := orderLevel_mem B hr hb (F (-1))
    dsimp only [diff,level]
    rw [←ae,←be]
    simpa [F] using sep a av b bv
  have right : diff 1<0 := by
    obtain ⟨a,av,ae⟩ := orderLevel_mem A hr ha (F 1)
    obtain ⟨b,bv,be⟩ := orderLevel_mem B hr hb (F 1)
    dsimp only [diff,level]
    rw [←ae,←be]
    simpa [F] using sep a av b bv
  obtain ⟨t,_,eq⟩ := intermediate_value_Ioo' (show (-1:ℝ)≤1 by norm_num) con.continuousOn ⟨right,left⟩
  have common : level A ha t=level B hb t := sub_eq_zero.mp eq
  obtain ⟨a,av,ae⟩ := orderLevel_mem A hr ha (F t)
  obtain ⟨b,bv,be⟩ := orderLevel_mem B hr hb (F t)
  have ab : a≠b := fun e => (sep a av b bv).ne (congrArg X e)
  have same : F t a=F t b := ae.trans (common.trans be.symm)
  have nz : F t≠0 := by
    intro zero
    obtain ⟨h₁,h₂⟩ := ind t (1-|t|) zero
    simp [h₁] at h₂
  have ua (x) (hx : x∈A) (he : F t x=level A ha t) : x=a := by
    exact (fiber_two gp (F t) nz av bv ab same (Finset.mem_union_left B hx) (he.trans ae.symm)).resolve_right
      fun e => (sep x hx b bv).ne (congrArg X e)
  have ub (x) (hx : x∈B) (he : F t x=level B hb t) : x=b := by
    exact (fiber_two gp (F t) nz av bv ab same (Finset.mem_union_right A hx) (he.trans (common.symm.trans ae.symm))).resolve_left
      fun e => (sep a av x hx).ne (congrArg X e.symm)
  obtain ⟨c,avoid,cut⟩ := regularThreshold (A∪B) (F t) (level A ha t)
  refine ⟨F t,c,nz,avoid,?_,?_⟩
  · have e := A.filter_congr (fun x hx => cut x (Finset.mem_union_left B hx))
    rw [e]
    exact uniqueLevel_card A hr ha (F t) a ua
  · have e := B.filter_congr (fun x hx => (cut x (Finset.mem_union_right A hx)).trans (by rw [common]))
    rw [e]
    exact uniqueLevel_card B hr hb (F t) b ub

end
end ConvexHoles
