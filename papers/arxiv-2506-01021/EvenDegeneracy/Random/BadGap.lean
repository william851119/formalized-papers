import EvenDegeneracy.Random.EqualColumns
import EvenDegeneracy.Random.Events

namespace EvenDegeneracy.Random.Bipartite
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {n m : ℕ}

theorem parityVector_rows (n m : ℕ) : parityVector (rowSet (n:=n) m)=rows := by
  funext x a
  simp [parityVector,rowSet,rows]

private theorem no_witness_local (side : Fin n→ℕ) (i : Fin m) (x : Graph n (m+1)) :
    witnesses side (merge (twoColumns n i) (inside _ x) (fun _=>0)) i=witnesses side x i := by
  ext a
  simp [witnesses,merge,twoColumns,inside]

theorem bad_gap_conditional {p : ℝ} (hp : 0≤p) (hq : p≤1) (side : Fin n→ℕ) (i : Fin m)
    (small : (n:ℝ)*exp (-2*((m+1-2:ℕ):ℝ)*pStar p) ≤ 1/4)
    (s : Fin n→Bit) (live : 0<prob (iidBits p hp hq _) (fun x : Graph n (m+1)=>rows x=s)) :
    prob (condition (iidBits p hp hq _) (fun x : Graph n (m+1)=>rows x=s) live)
      (fun x=>¬(witnesses side x i).Nonempty) ≤ 2*(1-pStar p)^(univ.filter (fun a=>side a=i.val%2)).card := by
  let T := twoColumns n i
  let P := iidBits p hp hq (Fin n × Fin (m+1))
  let ε := (n:ℝ)*exp (-2*((m+1-2:ℕ):ℝ)*pStar p)
  have sm : ε ≤ 1/4 := small
  have layers := remaining_layered n i
  have tr : Transformed ((m+1-2:ℕ):ℝ) (fun a : Fin n=>rowSet (m+1) a\T) :=
    ⟨_,layers,LinearEquiv.refl _ _,fun _=>rfl⟩
  have h := mask_affected hp hq T (rowSet (m+1)) tr (by linarith : ε<1/2) s (by rwa [parityVector_rows])
  simp only [parityVector_rows] at h
  let E (u : ↥T→Bit) := ¬(witnesses side (merge T u (fun _=>0)) i).Nonempty
  have comp : (fun x=>E (inside T x))=(fun x=>¬(witnesses side x i).Nonempty) :=
    funext (fun x=>congrArg (fun S : Finset (Fin n)=>¬S.Nonempty) (no_witness_local side i x))
  have upper := (event_bounds _ _ h E).2
  simp only [prob_after_push,comp] at upper
  refine upper.trans ?_
  have inv : (1-2*ε)⁻¹≤2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  exact mul_le_mul inv (prob_no_witness hp hq side i) (prob_nonneg ..) (by norm_num)

/-- Claim 3.18. The displayed finite bounds in the proof replace its implicit threshold on η. -/
theorem claim3_18 {p : ℝ} (hp : 0≤p) (hq : p≤1) (side : Fin n→ℕ)
    (half : ∀i : Fin m,(n:ℝ)/3≤((univ.filter (fun a=>side a=i.val%2)).card:ℝ))
    (small : (n:ℝ)*exp (-2*((m+1-2:ℕ):ℝ)*pStar p) ≤ 1/4)
    (s : Fin n→Bit) (live : 0<prob (iidBits p hp hq _) (fun x : Graph n (m+1)=>rows x=s)) :
    prob (condition (iidBits p hp hq _) (fun x : Graph n (m+1)=>rows x=s) live)
      (fun x=>¬separated side x) ≤ 2*(m+1)*exp (-(n:ℝ)*pStar p/3) := by
  let Q := condition (iidBits p hp hq _) (fun x : Graph n (m+1)=>rows x=s) live
  have events : (fun x : Graph n (m+1)=>¬separated side x) = fun x=>∃i,¬(witnesses side x i).Nonempty :=
    funext (fun _=>propext not_forall)
  rw [events]
  refine (prob_union_le Q _).trans ?_
  have star : 0≤pStar p := le_min hp (sub_nonneg.mpr hq)
  have star' : pStar p≤1 := (min_le_left ..).trans hq
  have each (i : Fin m) : prob Q (fun x=>¬(witnesses side x i).Nonempty) ≤ 2*exp (-(n:ℝ)*pStar p/3) := by
    refine (bad_gap_conditional hp hq side i small s live).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    let k := (univ.filter (fun a=>side a=i.val%2)).card
    calc
      (1-pStar p)^k ≤ (exp (-pStar p))^k := pow_le_pow_left₀ (sub_nonneg.mpr star') (by linarith [add_one_le_exp (-pStar p)]) k
      _ = exp (k*(-pStar p)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (half i) star])
  refine (sum_le_sum (fun i _=>each i)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith [exp_pos (-(n:ℝ)*pStar p/3)]

end
end EvenDegeneracy.Random.Bipartite
