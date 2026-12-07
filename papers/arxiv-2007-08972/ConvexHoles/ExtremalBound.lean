import ConvexHoles.GoodNet
import ConvexHoles.Perturbation

namespace ConvexHoles
open Finset
noncomputable section
open scoped Classical

/-- A hole-free set at a prescribed order is hole-free at every larger order. -/
theorem HoleFree.of_le {D l k : ℕ} {V : Finset (Space D)} (h : HoleFree V l)
    (le : l≤k) : HoleFree V k := by
  intro A sub card
  obtain ⟨B,ba,bc⟩ := exists_subset_card_eq (card ▸ le : l≤A.card)
  obtain ⟨x,hx,inter⟩ := h B (ba.trans sub) bc
  exact ⟨x,hx,interior_mono (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr ba)) inter⟩

def almostHoleBound (d : ℕ) (T ε : ℝ) : ℝ :=
  (2:ℝ)^d*((2:ℝ)^(d-1)*((1+ε)*T)-(1-ε)*T+1)

def BoundedHoles {d : ℕ} (V : Finset (Space d)) (K : ℝ) : Prop :=
  ∀ A : Finset (Space d), IsHole V A → (A.card:ℝ) ≤ K

private theorem parameter_one_le (d : ℕ) {T ε : ℝ} (hT : 0<T) (he : 0≤ε) :
    1 ≤ (2:ℝ)^(d+1)*((1+ε)*T)-2*((1-ε)*T)+2 := by
  have one := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=d)
  have ab : (1-ε)*T ≤ (1+ε)*T := mul_le_mul_of_nonneg_right (by linarith) hT.le
  have positive : 0 ≤ (1+ε)*T := mul_nonneg (by linarith) hT.le
  have scale := mul_le_mul_of_nonneg_right one positive
  rw [pow_succ]
  nlinarith only [scale,ab]

theorem goodParameter_pos (d : ℕ) {T ε : ℝ} (hT : 0<T) (he : 0≤ε) :
    0 < goodParameter (d+1) T ε := Nat.floor_pos.mpr (parameter_one_le d hT he)

/-- Perturbing the separated binary chart gives precisely the real-valued
threshold in Proposition 5, including the floor in Proposition 12. -/
theorem general_position_of_good_bound {d : ℕ} {T ε : ℝ}
    (hT : 0<T) (he : 0≤ε) (V : Finset (Space (d+1)))
    (hf : HoleFree V (2^d*goodParameter (d+1) T ε+1)) :
    ∃ A : Finset (Space (d+1)), A.card=V.card ∧ GeneralPosition A ∧
      BoundedHoles A (almostHoleBound (d+1) T ε) := by
  obtain ⟨g,_,gp,sz,preserves⟩ := general_position_perturb V (by omega) (by norm_num : (0:ℝ)<1)
  refine ⟨_,sz,gp,?_⟩
  intro B hole
  have maxcard : B.card ≤ 2^d*goodParameter (d+1) T ε := by
    by_contra! larger
    exact ((preserves _ hf).of_le larger).no_hole rfl hole
  have floorBd := Nat.floor_le (zero_le_one.trans (parameter_one_le d hT he))
  have scaled := mul_le_mul_of_nonneg_left floorBd (by positivity : (0:ℝ)≤2^d)
  have maxR : (B.card:ℝ) ≤ (2:ℝ)^d*goodParameter (d+1) T ε := by exact_mod_cast maxcard
  refine maxR.trans (scaled.trans_eq ?_)
  simp only [almostHoleBound,Nat.add_sub_cancel,pow_succ]
  ring

/-- Arbitrarily large examples with a common hole bound control Valtr's h(d). -/
theorem guaranteedSize_le_of_sets {d : ℕ} {K : ℝ} (hK : 0≤K)
    (sets : ∀ N : ℕ, ∃ V : Finset (Space d), N≤V.card ∧ GeneralPosition V ∧ BoundedHoles V K) :
    (guaranteedSize d:ℝ) ≤ K := by
  have hn : guaranteedSize d ≤ ⌊K⌋₊ := by
    apply csSup_le'
    rintro l ⟨N,guaranteed⟩
    obtain ⟨V,size,gp,bound⟩ := sets N
    obtain ⟨A,card,hole⟩ := guaranteed V size gp
    exact Nat.le_floor (card ▸ bound A hole)
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hK)

end
end ConvexHoles
