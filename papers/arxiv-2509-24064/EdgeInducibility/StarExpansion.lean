import EdgeInducibility.Corona

namespace EdgeInducibility.StarExpansion
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} (H : SimpleGraph V) (s : ℕ)

/-- The core vertices have label none. The other s labels are their private leaves. -/
def graph : SimpleGraph (V × Option (Fin s)) where
  Adj a b := match a.2,b.2 with
    | none,none => H.Adj a.1 b.1
    | some _,some _ => False
    | _,_ => a.1=b.1
  symm := ⟨by rintro ⟨a,(_|i)⟩ ⟨b,(_|j)⟩ h <;> first | exact H.symm h | exact h.symm | exact h⟩
  loopless := ⟨by rintro ⟨a,(_|i)⟩ <;> simp⟩

def labels : (Σ z : V×Bool,Fin (starWeight s z)) ≃ V×Option (Fin s) where
  toFun
    | ⟨(v,false),i⟩ => (v,some i)
    | ⟨(v,true),_⟩ => (v,none)
  invFun
    | (v,none) => ⟨(v,true),⟨0,by simp [starWeight]⟩⟩
    | (v,some i) => ⟨(v,false),i⟩
  left_inv := by
    rintro ⟨⟨v,b⟩,i⟩
    cases b
    · rfl
    · exact congrArg (fun z : Fin (starWeight s (v,true)) => (⟨(v,true),z⟩ : Σ q : V×Bool, Fin (starWeight s q))) (Subsingleton.elim (0 : Fin 1) i)
  right_inv := by rintro ⟨v,(_|i)⟩ <;> rfl

def blowupIso : blowup (corona H) (starWeight s) ≃g graph H s where
  toEquiv := labels s
  map_rel_iff' := by
    rintro ⟨⟨a,i⟩,x⟩ ⟨⟨b,j⟩,y⟩
    change (graph H s).Adj ((labels s) ⟨(a,i),x⟩) ((labels s) ⟨(b,j),y⟩) ↔ ((a=b ∧ i≠j) ∨ 0<(LocalGraph.plain H).mult (a,i) (b,j))
    cases i <;> cases j <;> simp [graph,labels,LocalGraph.plain_positive]

variable [Fintype V]
private def centers : V ↪ V×Option (Fin s) := ⟨fun v => (v,none),fun _ _ h => congrArg Prod.fst h⟩
private def leaves (v : V) : Fin s ↪ V×Option (Fin s) := ⟨fun i => (v,some i),fun _ _ h => Option.some.inj (congrArg Prod.snd h)⟩

theorem core_degree (v : V) : (graph H s).degree (v,none)=H.degree v+s := by
  let C := (H.neighborFinset v).map (centers s)
  let L := (univ : Finset (Fin s)).map (leaves s v)
  have dis : Disjoint C L := by
    rw [Finset.disjoint_left]
    intro x h k
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    obtain ⟨b,_,e⟩ := mem_map.mp k
    have bad : some b = (none : Option (Fin s)) := congrArg Prod.snd e
    contradiction
  have eq : (graph H s).neighborFinset (v,none)=C∪L := by
    ext z
    rcases z with ⟨b,(_|i)⟩ <;> simp [C,L,centers,leaves,graph,eq_comm]
  rw [←card_neighborFinset_eq_degree,eq,card_union_of_disjoint dis]
  simp [C,L]

theorem leaf_degree (v : V) (i : Fin s) : (graph H s).degree (v,some i)=1 := by
  have eq : (graph H s).neighborFinset (v,some i)={(v,none)} := by
    ext z
    rcases z with ⟨b,(_|j)⟩ <;> simp [graph,eq_comm]
  rw [←card_neighborFinset_eq_degree,eq,card_singleton]

/-- The core contributes e(H) edges and every added leaf contributes one. -/
theorem edge_count : (blowup (corona H) (starWeight s)).edgeFinset.card=H.edgeFinset.card+s*Fintype.card V := by
  have d := (graph H s).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_prod_type] at d
  simp only [Fintype.sum_option,leaf_degree,core_degree,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,sum_add_distrib,H.sum_degrees_eq_twice_card_edges] at d
  rw [(blowupIso H s).card_edgeFinset_eq]
  nlinarith

end
end EdgeInducibility.StarExpansion
