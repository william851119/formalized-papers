import EdgeInducibility.LocalPath

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- A local complete graph whose incidence sign at u on the u-v edge is c u v. -/
def signedComplete (c : V→V→Bool) : LocalGraph V where
  mult x y := if x.1≠y.1 ∧ x.2=c x.1 y.1 ∧ y.2=c y.1 x.1 then 1 else 0
  symm x y := by congr 1; apply propext; rw [ne_comm]; tauto
  loopless _ _ _ := by simp

theorem signedComplete_single (c : V→V→Bool) {u v : V} (ne : u≠v) :
    (signedComplete c).Single u v (c u v) (c v u) := by
  intro i j
  simp [signedComplete,ne]

def cycleSign (u v : Fin 3) : Bool := decide (v=u+1)
def cycleThree : LocalGraph (Fin 3) := signedComplete cycleSign

private theorem opposite {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    cycleSign i j≠cycleSign i k := by
  have h : ∀ i j k : Fin 3,i≠j → i≠k → j≠k → cycleSign i j≠cycleSign i k := by decide +kernel
  exact h i j k ij ik jk

/-- A separate vertex bipartition is allowed at each link. -/
def BipartiteLinks (F : Finset (Finset V)) : Prop :=
  ∃ c : V→V→Bool,∀ S∈F,∀ x∈S,∀ y∈S,∀ z∈S,x≠y → x≠z → y≠z → c x y≠c x z

private def incidentSign (G : LocalGraph V) (u v : V) := decide (∃ t,G.Single u v true t)

private theorem sign_of_single (G : LocalGraph V) {u v : V} {i j : Bool} (s : G.Single u v i j) :
    incidentSign G u v=i := by
  cases i
  · simp only [incidentSign,decide_eq_false_iff_not]
    rintro ⟨t,h⟩
    exact Bool.false_ne_true (s.unique h).1
  · simp [incidentSign,show ∃t,G.Single u v true t from ⟨j,s⟩]

theorem cycleThree_links [Fintype V] (H : LocalGraph V) :
    BipartiteLinks (cycleThree.copySets H) := by
  refine ⟨incidentSign H,?_⟩
  intro S hS x hx y hy z hz xy xz yz
  obtain ⟨e⟩ := mem_copySets.mp hS
  let i := e.vertex.symm ⟨x,hx⟩
  let j := e.vertex.symm ⟨y,hy⟩
  let k := e.vertex.symm ⟨z,hz⟩
  have ex : (e.vertex i).val=x := congrArg Subtype.val (e.vertex.apply_symm_apply _)
  have ey : (e.vertex j).val=y := congrArg Subtype.val (e.vertex.apply_symm_apply _)
  have ez : (e.vertex k).val=z := congrArg Subtype.val (e.vertex.apply_symm_apply _)
  have ij : i≠j := fun h=>xy (ex.symm.trans ((congrArg (fun a=>(e.vertex a).val) h).trans ey))
  have ik : i≠k := fun h=>xz (ex.symm.trans ((congrArg (fun a=>(e.vertex a).val) h).trans ez))
  have jk : j≠k := fun h=>yz (ey.symm.trans ((congrArg (fun a=>(e.vertex a).val) h).trans ez))
  have transfer (a b : Fin 3) (ne : a≠b) :
      incidentSign H (e.vertex a).val (e.vertex b).val=e.signs a (cycleSign a b) :=
    sign_of_single H ((signedComplete_single cycleSign ne).toIso e)
  rw [←ex,←ey,←ez,transfer i j ij,transfer i k ik]
  exact (e.signs i).injective.ne (opposite ij ik jk)

theorem link_family_embeds [Fintype V] (F : Finset (Finset V))
    (three : ∀S∈F,S.card=3) (links : BipartiteLinks F) :
    ∃ H : LocalGraph V,F⊆cycleThree.copySets H := by
  obtain ⟨c,hc⟩ := links
  refine ⟨signedComplete c,?_⟩
  intro S hS
  let e : Fin 3 ≃ S := Fintype.equivOfCardEq (by simp [three S hS])
  let σ (i : Fin 3) := align true (c (e i).val (e (i+1)).val)
  have nextNe (i : Fin 3) : i+1≠i := by fin_cases i <;> decide
  have distinct {i j : Fin 3} (ne : i≠j) : (e i).val≠(e j).val := fun h=>ne (e.injective (Subtype.ext h))
  have sign (i j : Fin 3) (ij : i≠j) : σ i (cycleSign i j)=c (e i).val (e j).val := by
    by_cases next : j=i+1
    · subst j
      simp [σ,cycleSign]
    · have diff := hc S hS _ (e i).prop _ (e j).prop _ (e (i+1)).prop
          (distinct ij) (distinct (nextNe i).symm) (distinct next)
      have yes : σ i true=c (e i).val (e (i+1)).val := align_apply _ _
      have no : σ i false≠σ i true := (σ i).injective.ne Bool.false_ne_true
      simp only [cycleSign,decide_eq_false next]
      rw [←yes] at diff
      have unique (a b d : Bool) (h₁ : a≠d) (h₂ : b≠d) : a=b := by
        cases a <;> cases b <;> cases d <;> simp_all
      exact unique _ _ _ no diff
  refine mem_copySets.mpr ⟨⟨e,σ,?_⟩⟩
  intro i j a b
  by_cases eq : i=j
  · subst j
    rw [cycleThree.loopless,LocalGraph.loopless]
  · simp only [cycleThree,restrict,clone,signedComplete]
    simp only [show (i≠j)=True from eq_true eq,show ((e i).val≠(e j).val)=True from eq_true (distinct eq),
      true_and,←sign i j eq,←sign j i (Ne.symm eq),Equiv.apply_eq_iff_eq]

theorem cycleThree_not_acyclic : ¬cycleThree.Acyclic := by
  intro h
  apply h
  refine ⟨2,id,fun _=>true,fun _=>false,?_,fun _=>Bool.false_ne_true⟩
  intro i
  have ne : i≠i+1 := by fin_cases i <;> decide
  have no : i≠i+1+1 := by fin_cases i <;> decide
  simp [id,cycleThree,signedComplete,cycleSign,ne,no]

end
end EdgeInducibility.LocalGraph
