import BrownErdosSos.NibbleSampling
import BrownErdosSos.PackingDegrees
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace BrownErdosSos.Packing.Thin
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*}

/-- Mean over the independent q-thinning of the given finite candidate set. -/
def mean (E : Finset X) (q : ℝ) (f : Finset X→ℝ) :=
  ∑T∈E.powerset,Nibble.weight E (fun _=>q) T*f T

theorem mean_sum (E : Finset X) (q : ℝ) (D : Finset Y) (f : Y→Finset X→ℝ) :
    mean E q (fun T=>∑j∈D,f j T)=∑j∈D,mean E q (f j) := by
  simp only [mean,mul_sum]; rw [sum_comm]

theorem mean_const (E : Finset X) (q c : ℝ) : mean E q (fun _=>c)=c := by
  simp [mean,←sum_mul,Nibble.prob_total]

theorem mean_add (E : Finset X) (q : ℝ) (f g : Finset X→ℝ) :
    mean E q (fun T=>f T+g T)=mean E q f+mean E q g := by simp [mean,mul_add,sum_add_distrib]
theorem mean_sub (E : Finset X) (q : ℝ) (f g : Finset X→ℝ) :
    mean E q (fun T=>f T-g T)=mean E q f-mean E q g := by simp [mean,mul_sub,sum_sub_distrib]
theorem mean_scale (E : Finset X) (q c : ℝ) (f : Finset X→ℝ) :
    mean E q (fun T=>c*f T)=c*mean E q f := by simp [mean,mul_sum,mul_left_comm]

theorem mean_congr (E : Finset X) (q : ℝ) {f g : Finset X→ℝ} (h : ∀T⊆E,f T=g T) :
    mean E q f=mean E q g := sum_congr rfl fun T hT=>congrArg (_*·) (h T (mem_powerset.mp hT))

theorem mean_mono (E : Finset X) {q : ℝ} (lo : 0≤q) (hi : q≤1) {f g : Finset X→ℝ}
    (h : ∀T⊆E,f T≤g T) : mean E q f≤mean E q g :=
  sum_le_sum fun T hT=>mul_le_mul_of_nonneg_left (h T (mem_powerset.mp hT))
    (Nibble.weight_nonneg (fun _ _=>⟨lo,hi⟩) (mem_powerset.mp hT))

theorem exists_ge_mean (E : Finset X) {q : ℝ} (lo : 0≤q) (hi : q≤1) (f : Finset X→ℝ) :
    ∃T⊆E,mean E q f≤f T := by
  obtain ⟨T,mem,maximal⟩ := exists_max_image E.powerset f (powerset_nonempty _)
  refine ⟨T,mem_powerset.mp mem,?_⟩
  rw [← mean_const E q (f T)]
  exact mean_mono E lo hi fun _ sub=>maximal _ (mem_powerset.mpr sub)

def present (A T : Finset X) : ℝ := if A⊆T then 1 else 0
theorem mean_present (E : Finset X) (q : ℝ) (A : Finset X) (sub : A⊆E) :
    mean E q (present A)=q^A.card := by
  have fact := Nibble.prob_all E (fun _=>q) A sub
  simp only [prod_const] at fact
  convert fact using 1
  unfold mean Nibble.prob
  apply sum_congr rfl
  intro T _
  by_cases a : A⊆T <;> simp [present,a]

theorem expected_occurrences (E : Finset X) (q : ℝ) (F : Finset (Finset X))
    (sub : ∀A∈F,A⊆E) (j : ℕ) (card : ∀A∈F,A.card=j) :
    mean E q (fun T=>((F.filter fun A=>A⊆T).card:ℝ))=F.card*q^j := by
  have eq (T : Finset X) : ((F.filter fun A=>A⊆T).card:ℝ)=∑A∈F,present A T := by
    simp only [present,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [mean_congr E q (fun T _=>eq T),mean_sum]
  simp only [sum_congr rfl fun A h=>show mean E q (present A)=q^j by rw [mean_present E q A (sub A h),card A h],
    sum_const,nsmul_eq_mul]

theorem inter_as_sum (R T : Finset X) : ((R∩T).card:ℝ)=∑x∈R,present {x} T := by
  simp only [present,singleton_subset_iff,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2

theorem mean_inter (E : Finset X) (q : ℝ) (R : Finset X) (sub : R⊆E) :
    mean E q (fun T=>((R∩T).card:ℝ))=R.card*q := by
  rw [mean_congr E q (fun T _=>inter_as_sum R T),mean_sum]
  have one (x) (hx : x∈R) : mean E q (present {x})=q := by
    rw [mean_present E q _ (singleton_subset_iff.mpr (sub hx)),card_singleton,pow_one]
  simp only [sum_congr rfl one,sum_const,nsmul_eq_mul]

theorem present_pair (x y : X) (T : Finset X) :
    present {x} T*present {y} T=present {x,y} T := by
  by_cases hx : x∈T <;> by_cases hy : y∈T <;> simp [present,insert_subset_iff,hx,hy]

theorem second_inter (E : Finset X) (q : ℝ) (R : Finset X) (sub : R⊆E) :
    mean E q (fun T=>((R∩T).card:ℝ)^2)=R.card*q+(R.card:ℝ)*(R.card-1)*q^2 := by
  have expansion (T : Finset X) : ((R∩T).card:ℝ)^2=∑x∈R,∑y∈R,present {x,y} T := by
    rw [inter_as_sum,pow_two,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _=>present_pair x y T
  rw [mean_congr E q (fun T _=>expansion T),mean_sum]
  have row (x) (hx : x∈R) :
      mean E q (fun T=>∑y∈R,present {x,y} T)=q+((R.card:ℝ)-1)*q^2 := by
    rw [mean_sum,←add_sum_erase R _ hx]
    have diagonal : mean E q (present {x,x})=q := by
      simp only [pair_eq_singleton]
      simpa using mean_present E q {x} (singleton_subset_iff.mpr (sub hx))
    have off (y) (hy : y∈R.erase x) : mean E q (present {x,y})=q^2 :=
      (mean_present E q _ (insert_subset (sub hx) (singleton_subset_iff.mpr (sub (mem_erase.mp hy).2)))).trans
        (by rw [card_pair (mem_erase.mp hy).1.symm])
    rw [diagonal,sum_congr rfl off,sum_const,nsmul_eq_mul,card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩)]
    simp
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul]
  ring

theorem variance (E : Finset X) (q : ℝ) (R : Finset X) (sub : R⊆E) :
    mean E q (fun T=>(((R∩T).card:ℝ)-R.card*q)^2)=R.card*q*(1-q) := by
  let μ : ℝ := R.card*q
  have expand (T : Finset X) : (((R∩T).card:ℝ)-R.card*q)^2=
      ((R∩T).card:ℝ)^2-(2*μ)*((R∩T).card:ℝ)+μ^2 := by dsimp [μ]; ring
  rw [mean_congr E q (fun T _=>expand T),mean_add,mean_sub,mean_scale,mean_const,
    mean_inter E q R sub,second_inter E q R sub]
  dsimp only [μ]
  ring

end
end BrownErdosSos.Packing.Thin
