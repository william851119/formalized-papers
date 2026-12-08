import EvenDegeneracy.Stars.DropRows

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section

theorem atValue_push {Ω Z U : Type*} [Fintype Ω] [Fintype Z]
    (P : Law Ω) (f : Ω→Z) (c : Z→U) (x : Ω) (pos : 0<P.mass x) :
    push (atValue P (c ∘ f) x pos) f = atValue (push P f) c (f x) (push_positive P f x pos) := by
  apply Law.ext_mass
  intro z
  rw [prob_push]
  simp only [atValue,prob_condition]
  change prob P (fun o=>f o=z ∧ c (f o)=c (f x))/prob P (fun o=>c (f o)=c (f x)) =
    (if c z=c (f x) then (push P f).mass z else 0)/prob (push P f) _
  rw [prob_after_push,prob_push]
  by_cases eq : c z=c (f x)
  · simp only [eq,if_true]
    congr 1
    apply congrArg (prob P)
    ext o
    exact and_iff_left_of_imp (fun h=>h ▸ eq)
  · simp only [eq,if_false]
    have exclude (o) : ¬(f o=z ∧ c (f o)=c (f x)) := fun h=>eq (h.1 ▸ h.2)
    simp [prob,exclude]

/-- Extra revelations on disjoint outside edges do not change the internal
law conditioned on its own revelation. -/
theorem separate_revelation {I U Z : Type*} [Fintype I] [DecidableEq I] {p : ℝ}
    (hp : 0≤p) (hq : p≤1) (T : Finset I) (c : (T→Bit)→U) (g : ({i // i∉T}→Bit)→Z)
    (x : I→Bit) (pos : 0<(iidBits p hp hq I).mass x) :
    let P := iidBits p hp hq I
    push (atValue P (fun o=>(g (outside T o),c (inside T o))) x pos) (inside T) =
      push (atValue P (c ∘ inside T) x pos) (inside T) := by
  let P := iidBits p hp hq I
  let f := g ∘ outside T
  let Q := atValue P f x pos
  let live := pos.trans_le (mass_le_prob P (fun o=>g (outside T o)=g (outside T x)) rfl)
  have marg : push Q (inside T)=iidBits p hp hq T :=
    (conditioned_split p hp hq T (fun z=>g z=g (outside T x)) live).2
  change push (atValue P (fun o=>(f o,(c ∘ inside T) o)) x pos) (inside T)=_
  rw [←atValue_pair,atValue_push,atValue_push]
  have same : push Q (inside T)=push P (inside T) := marg.trans (iid_inside ..).symm
  have transport (P₁ P₂ : Law (T→Bit)) (h : P₁=P₂) (p₁ : 0<P₁.mass (inside T x))
      (p₂ : 0<P₂.mass (inside T x)) : atValue P₁ c (inside T x) p₁=atValue P₂ c (inside T x) p₂ := by
    subst P₂
    rfl
  exact transport _ _ same _ _

namespace Side
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ} (D : Side V s N) (η : ℕ)

def outsideEdges := (internal D.kept ∪ D.sigma1 η ∪ D.sigma2 η)ᶜ
def partialInfo (x : Pair V→Bit) := (inside (internal (D.exposed η)) x,
  (fun a : D.exposed η=>parity x (star a.val D.kept)),parity x (internal D.kept))

theorem outside_eq : (D.unobserved η)ᶜ = D.outsideEdges η ∪ internal (D.exposed η) := by
  ext e
  have sub := internal_mono (inter_subset_left : D.exposed η⊆D.kept)
  have h {u : V} (a : u∈D.exposed η) := (mem_inter.mp a).1
  have noE {u : V} (a : u∈D.exposed η) : u∉D.early η := fun p=>D.early_not_kept p (h a)
  have noL {u : V} (a : u∈D.exposed η) : u∉D.late η := fun p=>D.late_not_kept p (h a)
  simp only [unobserved,outsideEdges,sigma0,sigma1,sigma2,internal,cross,mem_union,mem_sdiff,mem_compl,mem_edges]
  grind

omit [Fintype V] [LinearOrder V] in
private theorem inside_eq {T : Finset (Pair V)} (x y : Pair V→Bit) :
    inside T x=inside T y ↔ ∀e∈T,x e=y e :=
  ⟨fun h e he=>congrFun h ⟨e,he⟩,fun h=>funext fun e=>h e e.prop⟩

theorem base_iff (x y : Pair V→Bit) : D.baseInfo η x=D.baseInfo η y ↔
    inside (D.outsideEdges η) x=inside (D.outsideEdges η) y ∧ D.partialInfo η x=D.partialInfo η y := by
  unfold baseInfo partialInfo
  simp only [Prod.mk.injEq,inside_eq,D.outside_eq η,mem_union]
  grind

theorem base_law {p : ℝ} (hp : 0<p) (hq : p<1) (x : Pair V→Bit) :
    D.selected p hp hq (D.baseInfo η) x=D.selected p hp hq (D.partialInfo η) x := by
  let T := internal D.kept
  let P := edgeLaw V p hp hq
  let pos := edgeLaw_positive p hp hq x
  let c (u : T→Bit) := D.partialInfo η (merge T u (fun _=>0))
  let g (v : {i // i∉T}→Bit) := inside (D.outsideEdges η) (merge T (fun _=>0) v)
  have cEq (z) : c (inside T z) = D.partialInfo η z := by
    have agree (e) (h : e∈T) : merge T (inside T z) (fun _=>0) e=z e := by simp [merge,h,inside]
    refine Prod.ext (funext fun e=>agree _ (internal_mono (inter_subset_left : D.exposed η⊆D.kept) e.prop)) (Prod.ext ?_ ?_)
    · funext a
      exact sum_congr rfl fun e he=>agree _ (star_inside (mem_inter.mp a.prop).1 (Subset.refl _) he)
    · exact sum_congr rfl agree
  have gEq (z) : g (outside T z)=inside (D.outsideEdges η) z := by
    funext e
    have ne : e.val∉T := fun h=>mem_compl.mp e.prop (mem_union_left _ (mem_union_left _ h))
    exact merge_outside T (fun _=>0) (outside T z) e.val ne
  have first := atValue_congr P (f:=D.baseInfo η) (g:=fun o=>(g (outside T o),c (inside T o))) x pos
    (fun o=>by simp only [Prod.mk.injEq,gEq,cEq]; exact D.base_iff η o x)
  have second := atValue_congr P (f:=D.partialInfo η) (g:=c ∘ inside T) x pos
    (fun o=>by simp only [Function.comp_apply,cEq])
  unfold selected
  rw [first,second]
  exact separate_revelation hp.le hq.le T c g x pos

end Side
end
end EvenDegeneracy.Stars
