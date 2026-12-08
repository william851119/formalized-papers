import EdgeInducibility.LocalPathCopies
import EdgeInducibility.IteratedCopies
import Mathlib.Data.Fintype.Option

namespace EdgeInducibility
open Finset Filter LocalGraph
open scoped Classical
noncomputable section
variable {V W : Type*}

/-- A finite directed graph without a positive-length directed closed walk. -/
structure DAG (V : Type*) where
  edge : V→V→Prop
  acyclic : ¬DirectedClosed edge

namespace DAG
variable (D : DAG V)

/-- A directed path in a DAG has an initial, a middle and a terminal vertex.
The only possible additional arc among the three is the forward shortcut. -/
def pathSets [Fintype V] : Finset (Finset V) := univ.filter fun S=>
  ∃u c v,S={c,u,v} ∧ D.edge u c ∧ D.edge c v ∧ ¬D.edge u v

def localize [Fintype V] : LocalGraph V where
  mult x y := if (x.2=true ∧ y.2=false ∧ D.edge x.1 y.1) ∨
    (y.2=true ∧ x.2=false ∧ D.edge y.1 x.1) then 1 else 0
  symm x y := by simp only [or_comm]
  loopless x i j := by
    obtain ⟨rank,up⟩ := exists_directed_order D.acyclic
    have h : ¬D.edge x x := fun e=>Nat.lt_irrefl _ (up _ _ e)
    simp [h]

private theorem single_out [Fintype V] {u v : V} (arc : D.edge u v) :
    D.localize.Single u v true false := by
  obtain ⟨r,up⟩ := exists_directed_order D.acyclic
  have absent : ¬D.edge v u := fun e=>Nat.lt_asymm (up _ _ arc) (up _ _ e)
  intro i j
  cases i <;> cases j <;> simp [localize,absent,arc]

private theorem arc_of_mult [Fintype V] {u v : V} {s t : Bool} (h : 0<D.localize.mult (u,s) (v,t)) :
    (s=true ∧ t=false ∧ D.edge u v) ∨ (s=false ∧ t=true ∧ D.edge v u) := by
  change 0<(if _ then 1 else 0 : ℕ) at h
  split at h <;> grind

theorem local_paths [Fintype V] : pathThree.copySets D.localize=D.pathSets := by
  ext S
  constructor
  · intro h
    obtain ⟨c,u,v,eq,w⟩ := wedge_of_copy h
    obtain ⟨i,ni⟩ := w.negative
    obtain ⟨j,po⟩ := w.positive
    have en : D.edge u c := by
      have := D.arc_of_mult (u:=c) (v:=u) (s:=false) (t:=i) (by simp [ni false i])
      tauto
    have ep : D.edge c v := by
      have := D.arc_of_mult (u:=c) (v:=v) (s:=true) (t:=j) (by simp [po true j])
      tauto
    exact mem_filter.mpr ⟨mem_univ _,u,c,v,eq,en,ep,fun shortcut=>(D.single_out shortcut).not_null w.missing⟩
  · intro h
    obtain ⟨u,c,v,rfl,uc,cv,no⟩ := (mem_filter.mp h).2
    obtain ⟨r,up⟩ := exists_directed_order D.acyclic
    have back : ¬D.edge v u := fun e=>Nat.lt_irrefl _ ((up _ _ e).trans ((up _ _ uc).trans (up _ _ cv)))
    apply Wedge.copy
    exact ⟨⟨true,(D.single_out uc).reverse⟩,⟨false,D.single_out cv⟩,fun _ _=>by simp [localize,back,no]⟩

def extremum (n : ℕ) := sSup {t : ℕ | ∃ H : DAG (Fin n),H.pathSets.card=t}
def inducibility : ℝ := limsup (fun n:ℕ=>(extremum n:ℝ)/(n.choose 3:ℝ)) atTop

theorem paths_le [Fintype V] : D.pathSets.card≤(Fintype.card V).choose 3 := by
  rw [←D.local_paths]
  simpa only [copies,Fintype.card_fin] using pathThree.copies_le_choose D.localize

def empty (V : Type*) : DAG V := ⟨fun _ _=>False,by rintro ⟨k,v,h⟩; exact h 0⟩

theorem attained (n : ℕ) : ∃ H : DAG (Fin n),H.pathSets.card=extremum n := by
  apply Nat.sSup_mem (s:={t : ℕ | ∃H : DAG (Fin n),H.pathSets.card=t})
  · exact ⟨_,empty _,rfl⟩
  · exact ⟨n.choose 3,by rintro _ ⟨H,rfl⟩; simpa only [Fintype.card_fin] using H.paths_le⟩

theorem extremum_le (n : ℕ) : extremum n≤n.choose 3 := by
  obtain ⟨H,eq⟩ := attained n
  rw [←eq]
  simpa only [Fintype.card_fin] using H.paths_le

def relabel (e : V≃W) : DAG W where
  edge x y := D.edge (e.symm x) (e.symm y)
  acyclic := by rintro ⟨k,v,edges⟩; exact D.acyclic ⟨k,e.symm ∘ v,edges⟩

theorem count_le_extremum [Fintype V] : D.pathSets.card≤extremum (Fintype.card V) := by
  let e := Fintype.equivFin V
  let K := D.relabel e
  have iso : D.localize.Iso K.localize :=
    ⟨e,fun _=>Equiv.refl _,by intro x y i j; simp [K,relabel,localize]⟩
  have le := copies_le_of_iso pathThree iso
  unfold copies at le
  rw [D.local_paths,K.local_paths] at le
  refine le.trans (le_csSup (s:={t : ℕ | ∃H : DAG (Fin (Fintype.card V)),H.pathSets.card=t}) ?_ ⟨K,rfl⟩)
  exact ⟨_,by rintro _ ⟨H,rfl⟩; exact H.paths_le⟩
end DAG
end
end EdgeInducibility
