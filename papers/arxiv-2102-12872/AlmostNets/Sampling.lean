import AlmostNets.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X] {T : ℕ}

/-- The sample space is the uniform finite product. Each successful coordinate
contributes one hit. -/
def hits (A : Finset X) (z : Fin T → X) : ℕ := (univ.filter (fun i ↦ z i∈A)).card

omit [Nonempty X] in
theorem hits_mgf (A : Finset X) (s : ℝ) :
    (∑ z : Fin T → X, Real.exp (s*hits A z)) =
      ((Fintype.card X:ℝ)+(A.card:ℝ)*(Real.exp s-1))^T := by
  let w (x : X) : ℝ := if x∈A then Real.exp s else 1
  have product (z : Fin T → X) : Real.exp (s*hits A z)=∏ i,w (z i) := by
    rw [mul_comm,Real.exp_nat_mul]
    simp [w,Finset.prod_ite,hits]
  have one : ∑ x,w x=(Fintype.card X:ℝ)+(A.card:ℝ)*(Real.exp s-1) := by
    have eq (x : X) : w x=1+(if x∈A then Real.exp s-1 else 0) := by
      by_cases h : x∈A <;> simp [w,h]
    simp [eq,sum_add_distrib]
    ring
  simp_rw [product]
  rw [← Fintype.prod_sum]
  simp [one]

/-- Exponential Markov bound for any event in a finite product sample. -/
theorem hits_chernoff (A : Finset X) (s cut : ℝ) (B : Finset (Fin T → X))
    (event : ∀ z∈B, cut≤s*hits A z) :
    (B.card:ℝ)/(Fintype.card (Fin T → X):ℝ) ≤
      Real.exp ((T:ℝ)*((A.card:ℝ)/(Fintype.card X:ℝ))*(Real.exp s-1)-cut) := by
  let c : ℝ := Fintype.card X
  let p : ℝ := A.card/c
  let a := p*(Real.exp s-1)
  have cp : 0<c := Nat.cast_pos.mpr Fintype.card_pos
  have pm : p≤1 := (div_le_one cp).mpr (by dsimp [c]; exact_mod_cast A.card_le_univ)
  have pp : 0≤p := div_nonneg (Nat.cast_nonneg _) cp.le
  have na : 0≤1+a := by dsimp [a]; nlinarith [mul_nonneg pp (Real.exp_pos s).le]
  have sum : (B.card:ℝ)*Real.exp cut ≤ ∑ z : Fin T → X, Real.exp (s*hits A z) := by
    calc
      _ = ∑ z∈B,Real.exp cut := by simp
      _ ≤ ∑ z∈B,Real.exp (s*hits A z) := sum_le_sum (fun z hz ↦ Real.exp_le_exp.mpr (event z hz))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intro _ _ _; positivity)
  have eqa : (c+(A.card:ℝ)*(Real.exp s-1)) = (1+a)*c := by dsimp [a,p]; field_simp
  rw [hits_mgf,show (Fintype.card X:ℝ)=c from rfl,eqa,mul_pow] at sum
  have expbd : 1+a ≤ Real.exp a := by simpa [add_comm] using Real.add_one_le_exp a
  have pwr := pow_le_pow_left₀ na expbd T
  rw [← Real.exp_nat_mul] at pwr
  have up := sum.trans (mul_le_mul_of_nonneg_right pwr (pow_nonneg cp.le T))
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,show (Fintype.card X:ℝ)=c from rfl]
  rw [Real.exp_sub,div_le_div_iff₀ (pow_pos cp T) (Real.exp_pos cut)]
  have same : (T:ℝ)*((A.card:ℝ)/c)*(Real.exp s-1)=(T:ℝ)*a := by dsimp [a,p]; ring
  rw [same]
  exact up

private theorem exp_neg_quadratic (x : ℝ) (hx : 0<x) : Real.exp (-x) < 1-x+x^2/2 := by
  let f (t : ℝ) := 1-t+t^2/2-Real.exp (-t)
  have der (t : ℝ) : HasDerivAt f (-1+t+Real.exp (-t)) t := by
    dsimp [f]
    convert ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add (((hasDerivAt_id t).pow 2).div_const 2)).sub
      (Real.hasDerivAt_exp (-t) |>.comp t (hasDerivAt_id t).neg)) using 1
    all_goals first | rfl | simp
  have mono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ ↦ (der t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(der t).deriv]
    linarith only [Real.add_one_lt_exp (show -t ≠ 0 from neg_ne_zero.mpr (ne_of_gt ht))]
  have eq : f 0=0 := by simp [f]
  have h:=mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  rw [eq] at h
  dsimp [f] at h
  linarith

/-- The two one-sided binomial tail estimates used in the proof, for the exact
uniform product of T trials and a hit set A. The mean is m=T·|A|/|X|. -/
theorem binomial_tails (A : Finset X) {ε m : ℝ} (he : 0<ε) (hm : 0<m)
    (mean : (T:ℝ)*((A.card:ℝ)/(Fintype.card X:ℝ))=m) :
    ((univ.filter (fun z : Fin T → X ↦ (1+ε)*m<(hits A z:ℝ))).card:ℝ) /
      Fintype.card (Fin T → X) < Real.exp (-(ε^2/2-ε^3/2)*m) ∧
    ((univ.filter (fun z : Fin T → X ↦ (hits A z:ℝ)<(1-ε)*m)).card:ℝ) /
      Fintype.card (Fin T → X) < Real.exp (-(ε^2/2)*m) := by
  constructor
  · let s := Real.log (1+ε)
    have sp : 0<s := Real.log_pos (by linarith)
    apply (hits_chernoff A s (s*((1+ε)*m)) _ (fun z hz ↦ mul_le_mul_of_nonneg_left (mem_filter.mp hz).2.le sp.le)).trans_lt
    rw [mean,Real.exp_log (show 0<1+ε by linarith),Real.exp_lt_exp]
    have logBound := Real.le_log_one_add_of_nonneg he.le
    have divBound := (div_le_iff₀ (by linarith : 0<ε+2)).mp logBound
    have factor : ε-s*(1+ε)< -(ε^2/2-ε^3/2) := by
      have strong : 2*ε*(1+ε)≤s*(1+ε)*(ε+2) := by
        dsimp [s]; nlinarith only [mul_le_mul_of_nonneg_left divBound (by linarith : 0≤1+ε)]
      apply lt_of_mul_lt_mul_right (a:=ε+2) _ (by linarith)
      nlinarith only [strong,pow_pos he 3,pow_pos he 4]
    nlinarith only [mul_lt_mul_of_pos_right factor hm]
  · apply (hits_chernoff A (-ε) ((-ε)*((1-ε)*m)) _
      (fun z hz ↦ mul_le_mul_of_nonpos_left (mem_filter.mp hz).2.le (by linarith))).trans_lt
    rw [mean,Real.exp_lt_exp]
    nlinarith only [mul_lt_mul_of_pos_right (exp_neg_quadratic ε he) hm]

/-- Simultaneous success for the finitely many distinct type/filter tests.
The two tails share a budget of one half per test. -/
theorem simultaneous_samples {J : Type*} [Fintype J] (A : J → Finset X) {ε m : ℝ}
    (he : 0<ε) (hm : 0<m) (mean : ∀ j, (T:ℝ)*((A j).card:ℝ)/(Fintype.card X:ℝ)=m)
    (upper : (2*(Fintype.card J:ℝ))*Real.exp (-(ε^2/2-ε^3/2)*m)≤1)
    (lower : (2*(Fintype.card J:ℝ))*Real.exp (-(ε^2/2)*m)≤1) :
    ∃ z : Fin T → X, ∀ j, (1-ε)*m ≤ (hits (A j) z:ℝ) ∧ (hits (A j) z:ℝ) ≤ (1+ε)*m := by
  classical
  cases isEmpty_or_nonempty J with
  | inl emp => exact ⟨fun _ ↦ Classical.choice ‹Nonempty X›,fun j ↦ isEmptyElim j⟩
  | inr nonempty =>
    let total : ℝ := Fintype.card (Fin T → X)
    let k : ℝ := Fintype.card J
    let hi j := univ.filter (fun z : Fin T → X ↦ (1+ε)*m<(hits (A j) z:ℝ))
    let lo j := univ.filter (fun z : Fin T → X ↦ (hits (A j) z:ℝ)<(1-ε)*m)
    have positive : 0<total := Nat.cast_pos.mpr Fintype.card_pos
    have kp : 0<k := Nat.cast_pos.mpr Fintype.card_pos
    have cap j : (((hi j ∪ lo j).card:ℕ):ℝ) < total/k := by
      have tail := binomial_tails (A j) he hm (by simpa [mul_div_assoc] using mean j)
      have h1 : ((hi j).card:ℝ)/total < 1/(2*k) := tail.1.trans_le
        ((le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm,k] using upper))
      have h2 : ((lo j).card:ℝ)/total < 1/(2*k) := tail.2.trans_le
        ((le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm,k] using lower))
      have eq : 1/(2*k)*total+1/(2*k)*total=total/k := by field_simp; ring
      have union : (((hi j ∪ lo j).card:ℕ):ℝ)≤(hi j).card+(lo j).card := by exact_mod_cast card_union_le (hi j) (lo j)
      exact eq ▸ union.trans_lt (add_lt_add ((div_lt_iff₀ positive).mp h1) ((div_lt_iff₀ positive).mp h2))
    let allBad := univ.biUnion (fun j ↦ hi j ∪ lo j)
    have less : (allBad.card:ℝ)<total := calc
      _ ≤ ∑ j,(((hi j ∪ lo j).card:ℕ):ℝ) := by exact_mod_cast card_biUnion_le
      _ < ∑ _ : J,total/k := sum_lt_sum_of_nonempty (univ_nonempty) (fun j _ ↦ cap j)
      _ = total := by simp only [sum_const,card_univ,nsmul_eq_mul]; change k*(total/k)=_; field_simp
    obtain ⟨z,hz⟩ : ∃ z : Fin T → X, z∉allBad := by
      by_contra! h
      have all : allBad=univ := eq_univ_iff_forall.mpr h
      simp [all,total] at less
    refine ⟨z,fun j ↦ ?_⟩
    have avoid : z∉hi j ∪ lo j := fun mem ↦ hz (mem_biUnion.mpr ⟨j,mem_univ _,mem⟩)
    simpa [hi,lo,not_or,and_comm] using avoid

end
end AlmostNets
