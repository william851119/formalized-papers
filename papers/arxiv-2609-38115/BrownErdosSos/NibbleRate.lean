import BrownErdosSos.NibbleOpportunity

namespace BrownErdosSos.Nibble
open Finset Real
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X]

def increment (δ : ℝ) (h k C : ℕ) := δ/16*safeRate (δ/2) h k C

theorem increment_pos {δ : ℝ} (pos : 0<δ) (h k C : ℕ) : 0 < increment δ h k C := by
  unfold increment safeRate
  positivity

/-- At every live candidate the next-round eligibility has a lower bound
independent of the total number of rounds, once the degree is large enough. -/
theorem opportunity_rate (H : Factors X I) (Ω : Coins X) {h k C D T q : ℕ} {δ : ℝ}
    (bounds : DegreeBounds H h k C D) (sep : H.separated T) (large : 4≤D) (hT : T^2≤D)
    (δ0 : 0<δ) (δ1 : δ≤1) (time : q<Ω.horizon) (qt : q≤T)
    (bid : Ω.bid=δ/(8*D)) (past : ∀x∈H.edges,Ω.Pr (fun w=>x∈roll H w q)≤(1-δ)/D)
    {r : X} (hr : r∈H.edges) : increment δ h k C/D ≤ Ω.Pr (opportunity H q r) := by
  let z := (1-δ)/(D:ℝ)
  have z0 : 0≤z := div_nonneg (by linarith) (by positivity)
  have D4 : (4:ℝ)≤D := by exact_mod_cast large
  have dp : (0:ℝ)<D := by linarith
  have qp : (0:ℝ)≤q := by positivity
  have charge : (q:ℝ)^2≤D := by exact_mod_cast (Nat.pow_le_pow_left qt 2).trans hT
  have qd : (q:ℝ)≤D := by exact_mod_cast (show q≤D by nlinarith [Nat.le_add_left q 0,Nat.le_refl (q*(q-1))])
  have bp : 0≤Ω.bid := by rw [bid]; positivity
  have small : (q:ℝ)*Ω.bid≤δ/8 := by
    rw [bid,mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right qd δ0.le]
  have u0 : 0≤(q:ℝ)*Ω.bid := mul_nonneg qp bp
  have u1 : (q:ℝ)*Ω.bid≤1 := by linarith
  have u2 : ((q:ℝ)*Ω.bid)^2≤1/(D:ℝ) := by
    have le : (q:ℝ)*Ω.bid≤q/D := by
      rw [bid,mul_div_assoc',div_le_div_iff₀ (by positivity) dp]
      nlinarith [mul_nonneg (mul_nonneg qp dp.le) (show 0≤8-δ by linarith)]
    refine (pow_le_pow_left₀ u0 le 2).trans ?_
    rw [div_pow,div_le_div_iff₀ (by positivity) dp]
    nlinarith [mul_le_mul_of_nonneg_right charge dp.le]
  have load : (D:ℝ)*(z+Ω.bid)=1-7*δ/8 := by dsimp [z]; rw [bid]; field_simp; ring
  have marginal {i : I} (inc : i∈H.incident r) : ∀x∈(H.scope i).erase r,Ω.Pr (fun w=>x∈roll H w q)≤z :=
    fun x hx=>past x (bounds.supported i (mem_filter.mp inc).1 (mem_erase.mp hx).2)
  have res (i : I) (inc : i∈H.incident r) (mode : H.resource i=true) : δ/2≤Ω.Pr (safe H r q i) := by
    have size : (((H.scope i).erase r).card:ℝ)≤D := by exact_mod_cast
      (card_le_card (erase_subset r (H.scope i))).trans (bounds.capacity i (mem_filter.mp inc).1 mode)
    refine le_trans ?_ (safe_resource H Ω time r mode (marginal inc))
    linarith [mul_le_mul_of_nonneg_right size (add_nonneg z0 bp)]
  have conf (i : I) (inc : i∈H.incident r) (mode : H.resource i=false) :
      1-risk H D i≤Ω.Pr (safe H r q i) := by
    have ar := (bounds.arity i (mem_filter.mp inc).1 mode).1
    have loss := (pow_le_pow_of_le_one u0 u1 ar).trans u2
    have zz : z+Ω.bid≤1/(D:ℝ) := (le_div_iff₀ dp).mpr (by linarith [load])
    have base : z+Ω.bid+(q*Ω.bid)^(H.scope i).card≤2/D := by
      exact (add_le_add zz loss).trans_eq (by ring)
    have eq := card_erase_of_mem (mem_filter.mp inc).2
    refine le_trans ?_ (safe_conflict H Ω hr time qt sep inc mode (marginal inc))
    simp only [risk,mode,Bool.false_eq_true,if_false,eq]
    exact sub_le_sub_left (pow_le_pow_left₀ (by positivity) base _) 1
  have product := product_probability bounds hr large (show 0≤δ/2 by positivity) (by linarith)
    (fun i=>Ω.Pr (safe H r q i)) res conf
  have pastBid := Ω.ever_probability time.le r
  have good : 1/2≤1-Ω.Pr (fun w=>ever w q r) := by linarith
  have s0 : 0≤safeRate (δ/2) h k C := by unfold safeRate; positivity
  refine le_trans ?_ (opportunity_bound H Ω hr time qt sep)
  calc increment δ h k C / D = (1/2*Ω.bid)*safeRate (δ/2) h k C := by rw [increment,bid]; ring
       _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right good bp) product s0 (by positivity)

end
end BrownErdosSos.Nibble
