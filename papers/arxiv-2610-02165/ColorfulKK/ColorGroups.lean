import ColorfulKK.EdgeSupport
import ColorfulKK.ColorCounts

namespace ColorfulKK.ColorSizes
open Finset Real CliquePowers CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def group (u v : Fin r) (c : Option (Fin r)) : Fin 3 :=
  if c=some u then 0 else if c=some v then 1 else 2

def colorsIn (u v : Fin r) (j : Fin 3) : Finset (Fin r) := univ.filter fun c=>group u v (some c)=j
def count (u v : Fin r) (j : Fin 3) := ∑ c∈colorsIn u v j,(G.colorEdges c).card
def pairs (u v : Fin r) (j : Fin 3) := (colorsIn u v j).biUnion G.directedColor

omit [DecidableEq V] in
theorem group_counts (u v : Fin r) (uv : u≠v) :
    count G u v 0=(G.colorEdges u).card ∧ count G u v 1=(G.colorEdges v).card ∧
    count G u v 2=∑c∈(univ.erase u).erase v,(G.colorEdges c).card := by
  have z : colorsIn u v 0={u} := by ext c; simp [colorsIn,group]; split_ifs <;> simp_all
  have o : colorsIn u v 1={v} := by ext c; simp [colorsIn,group]; split_ifs <;> simp_all
  have t : colorsIn u v 2=(univ.erase u).erase v := by
    ext c; simp [colorsIn,group]; split_ifs <;> simp_all
  simp [count,z,o,t]

theorem pairs_bound (u v : Fin r) (j : Fin 3) : (pairs G u v j).card≤2*count G u v j := by
  apply (card_biUnion_le ..).trans
  rw [count,mul_sum]
  exact sum_le_sum fun c _=>G.card_directedColor c

theorem pair_member (u v : Fin r) (a : Triangle.Ω G) :
    G.pair 0 1 a∈pairs G u v (group u v (G.edgeColor 0 1 a)) := by
  have valid := G.colored a (by decide : (0:Fin 3)≠1)
  cases eq : G.edgeColor 0 1 a with
  | none => change (G.edgeColor 0 1 a).isSome=true at valid; simp [eq] at valid
  | some c => exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,rfl⟩,G.pair_mem_directedColor a (by decide) eq⟩

theorem color_cap (P : Law (Triangle.Ω G)) (sym : G.Symmetric P) (c : Fin r) :
    (push P (G.edgeColor 0 1)).mass (some c)≤1/3 := by
  let col (i : Fin 3) := G.edgeColor (k:=3) (ThreeColors.next i) (ThreeColors.prev i)
  have law (i : Fin 3) : push P (col i)=push P (G.edgeColor 0 1) := by
    have e := congrArg (fun L=>push L (fun p : V×V=>G.color p.1 p.2))
      (G.pair_symmetric sym (ThreeColors.prev_ne_next i).symm (by decide : (0:Fin 3)≠1))
    change push P ((fun p : V×V=>G.color p.1 p.2) ∘ G.pair (ThreeColors.next i) (ThreeColors.prev i))=
      push P ((fun p : V×V=>G.color p.1 p.2) ∘ G.pair 0 1)
    simpa only [push_comp] using e
  have atMost (a : Triangle.Ω G) : (∑i,if col i a=some c then P.mass a else 0)≤P.mass a := by
    let S := univ.filter (fun i=>col i a=some c)
    have inj : Function.Injective (fun i=>col i a) := by
      have h01 : col 0 a≠col 1 a := by
        change G.edgeColor 1 2 a≠G.edgeColor 2 0 a
        rw [G.edgeColor_comm 1 2]; exact G.proper_at a (by decide) (by decide) (by decide)
      have h02 : col 0 a≠col 2 a := by
        change G.edgeColor 1 2 a≠G.edgeColor 0 1 a
        rw [G.edgeColor_comm 0 1]; exact G.proper_at a (by decide) (by decide) (by decide)
      have h12 : col 1 a≠col 2 a := by
        change G.edgeColor 2 0 a≠G.edgeColor 0 1 a
        rw [G.edgeColor_comm 2 0]; exact G.proper_at a (by decide) (by decide) (by decide)
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h01 eq).elim | exact (h02 eq).elim | exact (h12 eq).elim | exact (h01 eq.symm).elim | exact (h02 eq.symm).elim | exact (h12 eq.symm).elim
    have small : S.card≤1 := card_le_one.mpr (fun i hi j hj=>inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
    rw [←sum_filter]
    change ∑_i∈S,P.mass a≤P.mass a
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤1 by exact_mod_cast small) (P.nonneg a)
  have cap : (∑i,(push P (col i)).mass (some c))≤1 := by
    simp_rw [push_mass]
    rw [sum_comm,←P.total]
    exact sum_le_sum fun a _=>atMost a
  simp only [law,Fin.sum_univ_three] at cap
  linarith

end
end ColorfulKK.ColorSizes
