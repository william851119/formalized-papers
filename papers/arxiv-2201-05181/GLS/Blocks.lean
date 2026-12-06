import GLS.Basic
import Mathlib.Data.Finset.Preimage

namespace GLS
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The connected blocks are complete, with no adjacency between different labels. -/
def blockGraph (s : I → ℕ) : SimpleGraph ((i : I) × Fin (s i)) where
  Adj x y := x.1=y.1 ∧ x≠y
  symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private def blockIn (s : I → ℕ) (i : I) : Fin (s i) ↪ ((i : I) × Fin (s i)) :=
  ⟨fun k ↦ ⟨i,k⟩,fun _ _ h ↦ by simpa only [Sigma.mk.inj_iff,heq_iff_eq,true_and] using h⟩

omit [Fintype I] [DecidableEq I] in
private theorem range_blockIn (s : I → ℕ) (i : I) (x : (j : I) × Fin (s j)) :
    x ∈ (univ.map (blockIn s i)) ↔ x.1=i := by
  obtain ⟨j,z⟩:=x
  constructor
  · intro h
    obtain ⟨a,_,e⟩:=mem_map.mp h
    exact (congrArg Sigma.fst e).symm
  · rintro rfl
    exact mem_map.mpr ⟨z,mem_univ _,rfl⟩

theorem block_degree (s : I → ℕ) (x : (i : I) × Fin (s i)) :
    (blockGraph s).degree x + 1 = s x.1 := by
  classical
  have eq : insert x ((blockGraph s).neighborFinset x) = univ.map (blockIn s x.1) := by
    ext y
    rw [range_blockIn,mem_insert,mem_neighborFinset]
    change y=x ∨ x.1=y.1 ∧ x≠y ↔ y.1=x.1
    by_cases h : x=y
    · simp [h]
    · simp [h,Ne.symm h,eq_comm]
  have ct:=congrArg Finset.card eq
  simpa [card_insert_of_notMem] using ct

theorem block_clique_count (s : I → ℕ) (t : ℕ) (ht : 0<t) :
    ((blockGraph s).cliqueFinset t).card = ∑ i, (s i).choose t := by
  classical
  let choices (i : I) := (univ : Finset (Fin (s i))).powersetCard t
  let f (z : (i : I) × ↥(choices i)) : ↥((blockGraph s).cliqueFinset t) := by
    obtain ⟨i,b,hb⟩:=z
    refine ⟨b.map (blockIn s i),mem_cliqueFinset_iff.mpr ⟨?_,(card_map _).trans (mem_powersetCard.mp hb).2⟩⟩
    intro x hx y hy ne
    obtain ⟨u,_,rfl⟩:=mem_map.mp hx
    obtain ⟨v,_,rfl⟩:=mem_map.mp hy
    exact ⟨rfl,ne⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,b,hb⟩ ⟨j,c,hc⟩ eq
      have he : b.map (blockIn s i)=c.map (blockIn s j) := congrArg Subtype.val eq
      obtain ⟨x,hx⟩ := Finset.card_pos.mp ((mem_powersetCard.mp hb).2.symm ▸ ht)
      have mem : blockIn s i x ∈ c.map (blockIn s j) := he ▸ mem_map_of_mem _ hx
      obtain ⟨y,_,ey⟩:=mem_map.mp mem
      have ji : j=i := congrArg Sigma.fst ey
      subst j
      obtain rfl := Finset.map_injective _ he
      rfl
    · rintro ⟨c,hc⟩
      have cl:=mem_cliqueFinset_iff.mp hc
      obtain ⟨x,hx⟩:= Finset.card_pos.mp (cl.card_eq.symm ▸ ht)
      have sub : c ⊆ univ.map (blockIn s x.1) := by
        intro y hy
        apply (range_blockIn ..).mpr
        by_cases eq : x=y
        · exact (congrArg Sigma.fst eq).symm
        · exact (cl.isClique hx hy eq).1.symm
      obtain ⟨b,hb,eq⟩:=Finset.subset_map_iff.mp sub
      have bc : b.card=t := by simpa [eq] using cl.card_eq
      exact ⟨⟨x.1,b,mem_powersetCard.mpr ⟨hb,bc⟩⟩,Subtype.ext eq.symm⟩
  have ct:=Fintype.card_congr (Equiv.ofBijective f bij)
  simpa only [Fintype.card_coe,Fintype.card_sigma,choices,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin] using ct.symm

/-- The graph consisting of a cliques of order Δ+1 and one clique of order b. -/
def blockSizes (a Δ b : ℕ) (i : Option (Fin a)) := i.elim b (fun _ ↦ Δ+1)

theorem extremal_example (t a Δ b : ℕ) (ht : 0<t) (hb : b≤Δ) :
    let s := blockSizes a Δ b
    let G := blockGraph s
    Fintype.card ((i : Option (Fin a)) × Fin (s i)) = a*(Δ+1)+b ∧
      (∀ v, G.degree v≤Δ) ∧ (G.cliqueFinset t).card = a*(Δ+1).choose t+b.choose t := by
  classical
  dsimp only
  constructor
  · simp [Fintype.card_sigma,Fintype.sum_option,blockSizes,Nat.add_comm]
  constructor
  · rintro ⟨i,v⟩
    have ct := block_degree (blockSizes a Δ b) ⟨i,v⟩
    cases i <;> simp [blockSizes] at ct <;> omega
  · rw [block_clique_count _ _ ht]
    simp [Fintype.sum_option,blockSizes,Nat.add_comm]

end
end GLS
