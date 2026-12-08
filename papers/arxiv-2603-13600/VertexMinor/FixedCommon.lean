import VertexMinor.RowTail
import VertexMinor.SubdivisionToggle

namespace VertexMinor.FreshEdges
open Finset Real SimpleGraph EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The exact no-common-neighbor probability for a fixed set in a Bernoulli graph. -/
theorem fixed_common (F : Finset V) {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    prob (graphLaw V p hp hq) (fun G=>¬∃ z∉F, ∀x∈F,G.Adj z x)=
      (1-p^F.card)^(Fᶜ : Finset V).card := by
  let P := graphLaw V p hp hq
  let rows (G : SimpleGraph V) (a : ↥Fᶜ) (b : ↥F) := (extract F G).1 (a,b)
  have law : push P rows=independentBlocks (fun _ : ↥Fᶜ=>iidBits p hp hq (↥F)) := by
    change push P (Function.curry ∘ Prod.fst ∘ extract F)=_
    rw [←push_comp,←push_comp,extract_law,independentPair_fst]
    exact rows_law hp hq
  let E (z : ↥Fᶜ→↥F→Bit) := (hits z (fun _=>1)).card=0
  have event (G : SimpleGraph V) : (¬∃ z∉F, ∀x∈F,G.Adj z x) ↔ E (rows G) := by
    change _ ↔ (hits (rows G) (fun _=>1)).card=0
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    simp only [mem_hits]
    constructor
    · intro fail a eq
      exact fail ⟨a.val,mem_compl.mp a.prop,fun x hx=>(first_adj F G a ⟨x,hx⟩).mp (congrFun eq ⟨x,hx⟩)⟩
    · rintro fail ⟨z,hz,adj⟩
      exact fail ⟨z,mem_compl.mpr hz⟩ (funext (fun x=>(first_adj F G _ x).mpr (adj x.val x.prop)))
  simp_rw [event]
  rw [←prob_after_push,law]
  simpa only [E,allOnes_mass,Fintype.card_coe] using no_hits (I:=↥Fᶜ) (iidBits p hp hq (↥F)) (fun _=>1)

theorem complement_law {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    push (graphLaw V p hp hq) (fun G=>Gᶜ)=graphLaw V (1-p) (by linarith) (by linarith) := by
  apply Law.ext_mass
  intro G
  rw [push_mass]
  have flip (H : SimpleGraph V) : Hᶜ=G ↔ H=Gᶜ := by rw [←compl_inj_iff,compl_compl]
  simp only [flip,sum_ite_eq',mem_univ,if_true,graphLaw_mass]
  apply prod_congr rfl
  rintro ⟨e,nd⟩ _
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ne : a≠b := fun eq=>nd (Sym2.mk_isDiag_iff.mpr eq)
    by_cases adj : G.Adj a b <;> simp [encode,bitMass,SimpleGraph.compl_adj,ne,adj]

end
end VertexMinor.FreshEdges
