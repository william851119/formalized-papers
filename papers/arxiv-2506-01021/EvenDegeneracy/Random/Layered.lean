import EvenDegeneracy.Random.Peeling

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def fresh {r : ℕ} (A : Fin (r+1) → Finset I) :=
  A 0 \ univ.biUnion (fun j : Fin r => A j.succ)

/-- Definition 3.8 with its terminal condition. In a one-row sequence the fresh set is the row. -/
def Layered (η : ℝ) : {r : ℕ} → (Fin r → Finset I) → Prop
  | 0, _ => True
  | _+1, A => η ≤ ((fresh A).card : ℝ) ∧ Layered η (fun j=>A j.succ)

def parityVector {r : ℕ} (A : Fin r → Finset I) (x : I → Bit) (j : Fin r) : Bit :=
  ∑i∈A j,x i

private theorem accumulate {c u v : ℝ} {r : ℕ} (hc : 0≤c) (hr : ((r+1:ℕ):ℝ)*c<1)
    (tail : (1-r*c)/2^r≤u ∧ u≤(1-r*c)⁻¹/2^r)
    (step : (1-c)/2*u≤v ∧ v≤(1+c)/2*u) :
    (1-((r+1:ℕ):ℝ)*c)/2^(r+1)≤v ∧ v≤(1-((r+1:ℕ):ℝ)*c)⁻¹/2^(r+1) := by
  push_cast at hr ⊢
  have rc : 0≤(r:ℝ)*c := by positivity
  have one : 0<1-(r+1)*c := by linarith
  have rest : 0<1-r*c := by linarith
  have coef : 0≤(1-c)/2 := by nlinarith
  have powpos : 0<(2:ℝ)^r := by positivity
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left tail.1 coef).trans step.1)
    rw [pow_succ]
    field_simp
    nlinarith [mul_nonneg rc hc]
  · refine (step.2.trans (mul_le_mul_of_nonneg_left tail.2 (by positivity))).trans ?_
    have frac : (1+c)/(1-r*c) ≤ 1/(1-(r+1)*c) := by
      apply (div_le_div_iff₀ rest one).mpr
      nlinarith [mul_nonneg hc (show 0≤((r:ℝ)+1)*c by positivity)]
    calc
      _ = ((1+c)/(1-r*c))/2^(r+1) := by rw [pow_succ]; ring
      _ ≤ _ := by simpa only [one_div] using div_le_div_of_nonneg_right frac (by positivity : 0≤(2:ℝ)^(r+1))

/-- Lemma 3.9. Every row, including the last, has at least η fresh Bernoulli coordinates. -/
theorem lemma3_9 {p η : ℝ} (hp : 0≤p) (hq : p≤1) {r : ℕ} (A : Fin r → Finset I)
    (layer : Layered η A) (small : (r:ℝ)*exp (-2*η*pStar p)<1) :
    UniformBits (r*exp (-2*η*pStar p)) (push (iidBits p hp hq I) (parityVector A)) := by
  let c := exp (-2*η*pStar p)
  let P := iidBits p hp hq I
  have hc : 0≤c := (exp_pos _).le
  have hstar : 0≤pStar p := le_min hp (sub_nonneg.mpr hq)
  induction r with
  | zero =>
    intro s
    rw [prob_push]
    have triv : (fun x=>parityVector A x=s) = fun _=>True :=
      funext (fun _=>propext ⟨fun _=>trivial, fun _=>Subsingleton.elim ..⟩)
    simp [triv,prob_true]
  | succ r ih =>
    let B (j : Fin r) := A j.succ
    intro s
    let E (x : I→Bit) := parityVector B x = fun j=>s j.succ
    have rsmall : (r:ℝ)*exp (-2*η*pStar p)<1 := by
      push_cast at small
      dsimp [c] at hc
      linarith
    have tail := ih B layer.2 rsmall (fun j=>s j.succ)
    rw [prob_push] at tail
    simp only [Fintype.card_fin] at tail ⊢
    have off (u v) : E (merge (fresh A) u v) ↔ E (merge (fresh A) (fun _=>0) v) := by
      have eq : parityVector B (merge (fresh A) u v) = parityVector B (merge (fresh A) (fun _=>0) v) := by
        funext j
        exact sum_congr rfl (fun i hi=>by
          have h : i∉fresh A := fun h=> (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)
          simp [merge,h])
      exact congrArg (· = fun j=>s j.succ) eq |> Iff.of_eq
    have step := parity_step hp hq (fresh A) (A 0) sdiff_subset (s 0) E off
    dsimp only at step
    have ac : exp (-2*((fresh A).card:ℝ)*pStar p)≤c := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right layer.1 hstar]
    have ep : 0≤prob P E := prob_nonneg ..
    have both : (fun x=>parityVector A x=s) = (fun x=>(∑i∈A 0,x i)=s 0 ∧ E x) := by
      funext x
      apply propext
      exact ⟨fun h=>⟨congrFun h 0,funext (fun j=>congrFun h j.succ)⟩,
        fun ⟨h0,hs⟩=>funext (Fin.cases h0 (fun i=>congrFun hs i))⟩
    rw [prob_push,both]
    apply accumulate hc small tail
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) ep).trans step.1,
      step.2.trans (mul_le_mul_of_nonneg_right (by linarith) ep)⟩

end
end EvenDegeneracy.Random
