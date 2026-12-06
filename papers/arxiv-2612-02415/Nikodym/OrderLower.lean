import Nikodym.PrimeScale
import Nikodym.Shells

/-! The uniform product matching lower bounds from a trace, a basis, and the norm criterion
for the fixed order. The fibers are selected in the proof. -/

namespace Nikodym

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ}

/-- The conclusions of the integral trace and norm facts used by both constructions. -/
structure FixedOrderData (ι R : Type*) [Fintype ι] [CommRing R] (h : ℕ) where
  basis : Module.Basis ι ℤ R
  card_basis : Fintype.card ι = h
  embeddings : Fin h → R →+* ℝ
  trace : R → ℤ
  integral_trace : ∀ x, (trace x:ℝ) = traceEval embeddings x
  positive_square : ∀ x, x ≠ 0 → 1 ≤ traceEval embeddings (x^2)
  basisBound : ℝ
  one_le_bound : 1 ≤ basisBound
  conjugate_bound : ∀ s j, |embeddings s (basis j)| ≤ basisBound

/-- A prime admits reduction when a reduction map has the verified norm lifting property. -/
def AdmitsReduction (O : FixedOrderData ι R h) (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ red : R →+* ZMod q, ∀ z, red z = 0 → (∀ s, |O.embeddings s z| < (q:ℝ)^(1/(h:ℝ))) → z = 0

theorem fixed_order_data_plane (O : FixedOrderData ι R h) (hh : 0 < h) :
    ∃ c > (0:ℝ), ∀ (q : ℕ) [Fact q.Prime], AdmitsReduction O q →
      c*(q:ℝ)^(3/(2:ℝ)-2/h) ≤ (productIM (ZMod q) 2:ℝ) := by
  let P := O.basisBound
  let D := 10*(h:ℝ)^2*P^2
  have P1 : 1 ≤ P := O.one_le_bound
  have P0 : 0 < P := by linarith
  have Dp : 0 < D := by unfold D; positivity
  let eligible (q : ℕ) := ∀ pr : Fact q.Prime, @AdmitsReduction _ _ _ _ _ O q pr
  obtain ⟨c,hc,hb⟩ := prime_fixed_order_bound 1 h hh D 1 (planeConstant h P) (planeExponent h)
    Dp (by norm_num) (planeConstant_pos h P P0.le) eligible (by
      intro q prime hr T1
      let T := (q:ℝ)^(1/(h:ℝ))/D
      have T0 : 0 ≤ T := by positivity
      obtain ⟨red,wrap⟩ := hr prime
      have lift (z : R) (hz : red z = 0) (small : ∀ s, |O.embeddings s z| < 10*h^2*P^2*T) : z = 0 := by
        apply wrap _ hz
        intro s
        apply (small s).trans_eq
        change D*((q:ℝ)^(1/(h:ℝ))/D) = _
        field_simp
      obtain ⟨X,hX,sphere,xc⟩ := plane_square_shell O.basis O.embeddings O.trace O.integral_trace O.card_basis P T T0 O.conjugate_bound
      obtain ⟨Y,hY,level,yc⟩ := box_trace_shell O.basis O.embeddings O.trace O.integral_trace O.card_basis P T P0.le T0 O.conjugate_bound
      exact fixed_order_plane O.basis O.embeddings red O.card_basis hh P T P1 T1 O.conjugate_bound lift
        O.positive_square X Y hX hY (fun x hx x' hx' ↦ sphere x' hx' x hx) (fun y hy y' hy' ↦ level y' hy' y hy) xc yc)
  refine ⟨c,hc,?_⟩
  intro q prime good
  simpa only [planeExponent_div _ hh] using hb q (fun _ ↦ good)

theorem fixed_order_data_mixed (O : FixedOrderData ι R h) (hh : 0 < h) (k : ℕ) :
    ∃ c > (0:ℝ), ∀ (q : ℕ) [Fact q.Prime], AdmitsReduction O q →
      c*(q:ℝ)^((k:ℝ)+1-(1/(2:ℝ))^k-((k:ℝ)+2)/h) ≤ (productIM (ZMod q) (k+1):ℝ) := by
  let P := O.basisBound
  let D := 10*(h:ℝ)^2*P^2
  have P1 : 1 ≤ P := O.one_le_bound
  have P0 : 0 < P := by linarith
  have Dp : 0 < D := by unfold D; positivity
  let eligible (q : ℕ) := ∀ pr : Fact q.Prime, @AdmitsReduction _ _ _ _ _ O q pr
  obtain ⟨c,hc,hb⟩ := prime_fixed_order_bound k h hh D ((2:ℝ)^(2^k:ℕ)) (mixedConstant k h P) (mixedExponent k h)
    Dp (by positivity) (mixedConstant_pos k h P P0 hh) eligible (by
      intro q prime hr Tlarge
      let T := (q:ℝ)^(1/(h:ℝ))/D
      have T0 : 0 < T := div_pos (Real.rpow_pos_of_pos (by exact_mod_cast prime.out.pos) _) Dp
      obtain ⟨red,wrap⟩ := hr prime
      have lift (z : R) (hz : red z = 0) (small : ∀ s, |O.embeddings s z| < 10*h^2*P^2*T) : z = 0 := by
        apply wrap _ hz
        intro s
        apply (small s).trans_eq
        change D*((q:ℝ)^(1/(h:ℝ))/D) = _
        field_simp
      obtain ⟨X,hX,sphere,xc⟩ := digit_square_shell O.basis O.embeddings O.trace O.integral_trace O.card_basis hh
        (dyadicRadix T) (dyadicRadix_large T k Tlarge) P T P1 T0.le O.conjugate_bound (dyadicRadix_cap T T0)
      obtain ⟨Y,hY,level,yc⟩ := box_trace_shell O.basis O.embeddings O.trace O.integral_trace O.card_basis P T P0.le T0.le O.conjugate_bound
      exact fixed_order_mixed O.basis O.embeddings red O.card_basis hh P T P1 Tlarge O.conjugate_bound lift
        O.positive_square X Y hX hY (fun x hx x' hx' ↦ sphere x' hx' x hx) (fun y hy y' hy' ↦ level y' hy' y hy) xc yc)
  refine ⟨c,hc,?_⟩
  intro q prime good
  simpa only [mixedExponent_div _ _ hh] using hb q (fun _ ↦ good)

end Nikodym
