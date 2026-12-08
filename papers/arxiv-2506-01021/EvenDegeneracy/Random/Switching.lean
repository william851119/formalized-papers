import EvenDegeneracy.Random.Bipartite
import EvenDegeneracy.Random.Toggles

namespace EvenDegeneracy.Random.Bipartite
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {n m : ℕ}

theorem swapAt_cols (side : Fin n→ℕ) (i : Fin m) (x : Graph n (m+1)) (a : Fin n)
    (mem : a∈witnesses side x i) : cols (swapAt i a x) = toggle i (cols x) := by
  have diff := (mem_filter.mp mem).2.2
  funext j
  have cell (v : Fin n) : swapAt i a x (v,j) = x (v,j) +
      (if v=a then (if j=i.castSucc ∨ j=i.succ then 1 else 0) else 0) := by
    by_cases eq : v=a
    · subst v
      by_cases left : j=i.castSucc
      · subst j
        simpa [swapAt] using (bit_add_one_of_ne _ _ diff).symm
      · by_cases right : j=i.succ
        · subst j
          simpa [swapAt] using (bit_add_one_of_ne _ _ diff.symm).symm
        · simp [swapAt,left,right,Equiv.swap_apply_of_ne_of_ne left right]
    · simp [swapAt,eq]
  simp only [cols,cell,sum_add_distrib,sum_ite_eq',mem_univ,if_true,toggle]
  split <;> simp_all

theorem switch_cols (side : Fin n→ℕ) (i : Fin m) (x : Graph n (m+1)) (good : separated side x) :
    cols (switch side i x)=toggle i (cols x) := by
  rw [switch,dif_pos (good i)]
  exact swapAt_cols side i x _ (min'_mem ..)

theorem switch_rows (side : Fin n→ℕ) (i : Fin m) (x : Graph n (m+1)) : rows (switch side i x)=rows x := by
  unfold switch
  split <;> first | apply swapAt_rows | rfl

theorem switch_mass {p : ℝ} (hp : 0≤p) (hq : p≤1) (side : Fin n→ℕ) (i : Fin m) (x : Graph n (m+1)) :
    (iidBits p hp hq _).mass (switch side i x)=(iidBits p hp hq _).mass x := by
  unfold switch
  split <;> first | exact swapAt_mass hp hq .. | rfl

theorem switch_separated (side : Fin n→ℕ) (i : Fin m) (x : Graph n (m+1)) :
    separated side (switch side i x) ↔ separated side x := by simp only [separated,switch_witnesses]

/-- Claim 3.19. Conditional on successful switches and fixed row parities, the column parities
are exactly uniform on the one compatible parity class. -/
theorem claim3_19 {p : ℝ} (hp : 0≤p) (hq : p≤1) (side : Fin n→ℕ) (s : Fin n→Bit)
    (live : 0<prob (iidBits p hp hq _) (fun x : Graph n (m+1)=>separated side x ∧ rows x=s)) :
    FixedParity (push (condition (iidBits p hp hq _) (fun x : Graph n (m+1)=>separated side x ∧ rows x=s) live) cols)
      (∑a,s a) := by
  let P := iidBits p hp hq (Fin n × Fin (m+1))
  let E (x : Graph n (m+1)) := separated side x ∧ rows x=s
  apply fixed_of_adjacent
  · intro t bad
    change (push (condition P E live) cols).mass t=0
    rw [prob_push,prob_condition]
    have nope (x : Graph n (m+1)) : ¬(cols x=t ∧ E x) := by
      rintro ⟨ct,_,rs⟩
      exact bad (ct ▸ rs ▸ (total_parity x).symm)
    simp only [prob,nope,if_false,sum_const_zero,zero_div]
  · intro i t
    change (push (condition P E live) cols).mass (toggle i t)=(push (condition P E live) cols).mass t
    simp only [prob_push,prob_condition]
    congr 1
    unfold prob
    let e := (switch_involutive side i).toPerm _
    conv_lhs => rw [←Equiv.sum_comp e]
    apply sum_congr rfl
    intro x _
    have sx : e x=switch side i x := rfl
    have preserve : E (e x) ↔ E x := by simp only [E,sx,switch_separated,switch_rows]
    by_cases good : E x
    · have flip := switch_cols side i x good.1
      have eq : cols (e x)=toggle i t ↔ cols x=t := by rw [sx,flip,(toggle_involutive i).injective.eq_iff]
      simp only [preserve,good,and_true,eq]
      simp only [sx,P,switch_mass hp hq]
    · simp only [preserve,good,and_false,if_false]

end
end EvenDegeneracy.Random.Bipartite
