import NearlyEven.BitProduct

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def certain (u : Bit) : ℝ := if u=0 then 0 else 1

theorem bitMass_certain (u b : Bit) : bitMass (certain u) b = if b=u then 1 else 0 := by
  rcases bit_cases u with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> simp [certain,bitMass]

omit [DecidableEq I] in
theorem product_certain (v w : I→Bit) :
    (∏ i,bitMass (certain (v i)) (w i)) = if w=v then 1 else 0 := by
  simp only [bitMass_certain]
  by_cases eq : w=v
  · subst w; simp
  · obtain ⟨i,ne⟩ : ∃ i,w i≠v i := by by_contra! all; exact eq (funext all)
    rw [if_neg eq]
    exact prod_eq_zero (mem_univ i) (if_neg ne)

def frozenRates (θ : I→ℝ) (T : Finset I) (v : {i : I // i∉T}→Bit) (i : I) :=
  if h : i∈T then θ i else certain (v ⟨i,h⟩)

omit [Fintype I] in
theorem frozen_nonneg (θ : I→ℝ) (lo : ∀i,0≤θ i) (T : Finset I) (v : {i : I // i∉T}→Bit) (i : I) :
    0≤frozenRates θ T v i := by
  unfold frozenRates certain; split <;> first | exact lo _ | (split <;> norm_num)

omit [Fintype I] in
theorem frozen_le_one (θ : I→ℝ) (hi : ∀i,θ i≤1) (T : Finset I) (v : {i : I // i∉T}→Bit) (i : I) :
    frozenRates θ T v i ≤ 1 := by
  unfold frozenRates certain; split <;> first | exact hi _ | (split <;> norm_num)

theorem freeze_expectation (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (v : {i : I // i∉T}→Bit) (f : (I→Bit)→ℝ) :
    (∑x,(bitPi (frozenRates θ T v) (frozen_nonneg θ lo T v) (frozen_le_one θ hi T v)).mass x * f x) =
    ∑u,(bitPi (fun i:↥T=>θ i) (fun i=>lo i) (fun i=>hi i)).mass u * f (merge T u v) := by
  rw [bitPi_split _ _ _ T]
  have off (i : {i : I // i∉T}) : frozenRates θ T v i = certain (v i) := dif_neg i.property
  have on (i : ↥T) : frozenRates θ T v i=θ i := dif_pos i.property
  have outer (w : {i : I // i∉T}→Bit) :
      (∏ i : {i : I // i∉T},bitMass (frozenRates θ T v i) (w i)) = if w=v then 1 else 0 := by
    simpa only [off] using product_certain v w
  simp only [bitPi,outer,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  simp only [on]

def xorEquiv (s : I→Bit) : (I→Bit) ≃ (I→Bit) where
  toFun x i := x i+s i
  invFun x i := x i+s i
  left_inv x := by funext i; exact (add_assoc ..).trans (by rw [CharTwo.add_self_eq_zero,add_zero])
  right_inv x := by funext i; exact (add_assoc ..).trans (by rw [CharTwo.add_self_eq_zero,add_zero])

omit [Fintype I] [DecidableEq I] in
theorem flip_nonneg (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (s : I→Bit) (i : I) :
    0≤flipRate (θ i) (s i) := by
  unfold flipRate; split <;> first | exact lo i | exact sub_nonneg.mpr (hi i)

omit [Fintype I] [DecidableEq I] in
theorem flip_le_one (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (s : I→Bit) (i : I) :
    flipRate (θ i) (s i)≤1 := by
  unfold flipRate; split <;> first | exact hi i | linarith [lo i]

theorem flip_expectation (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (s : I→Bit) (f : (I→Bit)→ℝ) :
    (∑x,(bitPi θ lo hi).mass x*f (xorEquiv s x)) =
    ∑y,(bitPi (fun i=>flipRate (θ i) (s i)) (flip_nonneg θ lo hi s) (flip_le_one θ lo hi s)).mass y*f y := by
  rw [←(xorEquiv s).symm.sum_comp (fun x=>(bitPi θ lo hi).mass x*f (xorEquiv s x))]
  simp only [Equiv.apply_symm_apply,bitPi,bitMass_flip,xorEquiv]
  rfl

end
end NearlyEven
