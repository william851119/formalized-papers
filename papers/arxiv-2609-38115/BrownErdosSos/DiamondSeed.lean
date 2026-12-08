import BrownErdosSos.Diamond
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

namespace BrownErdosSos.Diamond
open Finset
open scoped Classical
noncomputable section

theorem edge_count (t d : ℕ) (positive : 0<d) : (edges t d).card=2 := by
  simp [edges,two_edges t d positive]

theorem reserve_count (t d : ℕ) :
    (shadow (edges t d) t).card+1=2*(t+d).choose t := by
  classical
  letI : DecidableEq (Finset (Vertex t d)) := fun a b=>Classical.propDecidable (a=b)
  letI : DecidableEq (Vertex t d) := fun a b=>Classical.propDecidable (a=b)
  let A := edge t d false
  let B := edge t d true
  have count := card_union_add_card_inter (A.powersetCard t) (B.powersetCard t)
  have common : (A∩B).card=t := by
    have eq : A∩B=core t d := by
      ext v
      rcases v with x|⟨i,x⟩ <;> simp [A,B,edge]
    rw [eq,core_card]
  have meet : A.powersetCard t∩B.powersetCard t=(A∩B).powersetCard t := by
    ext p
    simp only [mem_inter,mem_powersetCard,subset_inter_iff]
    tauto
  rw [meet,card_powersetCard,common,Nat.choose_self,card_powersetCard,card_powersetCard] at count
  have cover : shadow (edges t d) t=A.powersetCard t∪B.powersetCard t := by
    ext p
    simp [edges,A,B,shadow]
  rw [cover]
  simpa only [A,B,edge_card,two_mul] using count

/-- The starting diamond for Proposition 3.7. Its two edges reserve all
of their t-subsets, and just the core is counted twice. -/
theorem seed_ratio (r t : ℕ) (tr : t<r) :
    (seed r t tr.le).ratio=(2:ℝ)/(2*(r.choose t:ℝ)-1) := by
  have count := reserve_count t (r-t)
  rw [show t+(r-t)=r by omega] at count
  have eq : ((shadow (edges t (r-t)) t).card:ℝ)+1=2*(r.choose t:ℝ) := by exact_mod_cast count
  change ((edges t (r-t)).card:ℝ)/_=_
  rw [edge_count _ _ (by omega)]
  congr 1
  exact eq_sub_of_add_eq eq

theorem seed_friendly (r t a : ℕ) (tr : t<r) (ht : 2≤t) :
    Friendly (seed r t tr.le) a 1 := by
  let E := edges t (r-t)
  have count : E.card=2 := edge_count _ _ (by omega)
  have all : (vertices E).card=t+2*(r-t) := by
    rw [spanning]
    simp [Vertex,Fintype.card_sum,Fintype.card_prod]
  refine ⟨?_,?_,?_⟩
  · intro l lo _ B sub c
    change B⊆E at sub
    have le := card_le_card sub
    have eq : B=E := eq_of_subset_of_card_le sub (by omega)
    subst B
    rw [all]
    have len : l=2 := by omega
    rw [len,Nat.mul_two]
    omega
  · intro l low _ _ B sub c
    have le := card_le_card sub
    change B.card≤E.card at le
    omega
  · intro p size miss
    apply (lt_mu_iff ..).mpr
    intro B sub tight covers
    by_contra! small
    have one : B.card=1 := le_antisymm small (card_pos.mpr tight.1)
    obtain ⟨e,rfl⟩ := card_eq_one.mp one
    apply miss
    simp only [seed,shadow,mem_biUnion,mem_powersetCard]
    exact ⟨e,sub (mem_singleton_self _),by simpa [vertices] using covers,size⟩

end
end BrownErdosSos.Diamond
