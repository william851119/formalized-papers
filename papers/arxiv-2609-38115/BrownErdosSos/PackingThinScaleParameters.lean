import BrownErdosSos.PackingThinScaleCosts

namespace BrownErdosSos.Packing.Thin
open Finset Filter
open scoped Topology
noncomputable section

/-- Constants needed by the finite thinning estimate at host size n. -/
structure ScaleAt (a t k L C D n : ℕ) (η ρ J : ℝ) (A B : ℕ→ℝ) : Prop where
  npos : 0<n
  dpos : 0<D
  cpos : 0<C
  capacity : J≤η^2*D
  lower : (D:ℝ)≤ρ*n^a
  root : 1/η≤quarterRoot n
  choose : (n:ℝ)^t≤(2*t.factorial:ℝ)*(n.choose t:ℝ)
  heavy : heavyConstant k A ρ*(2*t.factorial:ℝ)*J≤η*C
  dense : denseConstant L D B ρ*(2*t.factorial:ℝ)*J≤η*D*n

/-- The conflict degree constant is fixed before the girth radius, the desired
degree, and finally the size of the host are chosen. -/
theorem scale_parameters (a t k : ℕ) (ap : 0<a) {η ρ : ℝ} (ηp : 0<η) (ρp : 0<ρ)
    (J : ℝ) (A B : ℕ→ℝ) : ∃C : ℕ,∀L D₀ : ℕ,∃D≥D₀,∀ᶠ n : ℕ in atTop,ScaleAt a t k L C D n η ρ J A B := by
  obtain ⟨c,hc⟩ := exists_nat_gt (heavyConstant k A ρ*(2*t.factorial:ℝ)*J/η)
  let C := c+1
  have Cpos : 0<C := Nat.zero_lt_succ c
  have csize : heavyConstant k A ρ*(2*t.factorial:ℝ)*J≤η*C := by
    have cap := (div_lt_iff₀ ηp).mp hc
    dsimp [C]; push_cast; linarith
  refine ⟨C,fun L D₀=>?_⟩
  obtain ⟨d,hd⟩ := exists_nat_gt (J/η^2)
  let D := d+D₀+1
  have Dpos : 0<D := by dsimp [D]; omega
  have dd : (0:ℝ)<D := by exact_mod_cast Dpos
  have dsize : J≤η^2*D := by
    have cap := (div_lt_iff₀ (pow_pos ηp 2)).mp hd
    have dD : (d:ℝ)≤D := by exact_mod_cast (show d≤D by dsimp [D]; omega)
    linarith [mul_le_mul_of_nonneg_right dD (sq_nonneg η)]
  refine ⟨D,by dsimp [D]; omega,?_⟩
  have natTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have fourth : Tendsto quarterRoot atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp natTop)
  let M := denseConstant L D B ρ*(2*t.factorial:ℝ)*J
  filter_upwards [choose_scale t,fourth.eventually_ge_atTop (1/η),natTop.eventually_ge_atTop (D/ρ),
    natTop.eventually_ge_atTop (M/(η*D)),eventually_ge_atTop (1:ℕ)] with n layer root base cost one
  have low : (1:ℝ)≤n := by exact_mod_cast one
  have power : (n:ℝ)≤(n:ℝ)^a := by simpa using pow_le_pow_right₀ low (show 1≤a by omega)
  refine ⟨by omega,Dpos,Cpos,dsize,?_,root,layer,csize,?_⟩
  · have bound := (div_le_iff₀ ρp).mp base
    linarith [mul_le_mul_of_nonneg_right power ρp.le]
  · have bound := (div_le_iff₀ (mul_pos ηp dd)).mp cost
    linarith only [bound]

theorem ScaleAt.sample {a t k L C D n : ℕ} {η ρ J K : ℝ} {A B : ℕ→ℝ}
    (s : ScaleAt a t k L C D n η ρ J A B) (pos : 0<η) (small : η≤1/8)
    (rp : 0<ρ) (regular : ρ*(n:ℝ)^a≤K) : 0≤fraction η D K ∧ fraction η D K≤1 := by
  have bounds := scale_fraction (D:=D) pos small rp s.npos regular
  have nn : (0:ℝ)<n := by exact_mod_cast s.npos
  exact ⟨bounds.1,bounds.2.trans ((div_le_one (by positivity)).mpr s.lower)⟩

theorem ScaleAt.accuracy {a t k L C D n : ℕ} {η ρ J K R : ℝ} {A B : ℕ→ℝ}
    (s : ScaleAt a t k L C D n η ρ J A B) (pos : 0<η) (kp : 0≤K)
    (h : |R-K|≤K/quarterRoot n) : (1-η)*K≤R ∧ R≤(1+η)*K := by
  have qp := quarterRoot_pos s.npos
  have hi : 1≤quarterRoot n*η := (div_le_iff₀ pos).mp s.root
  have quotient : K/quarterRoot n≤η*K := (div_le_iff₀ qp).mpr (by
    linarith [mul_le_mul_of_nonneg_right hi kp])
  obtain ⟨low,up⟩ := abs_le.mp (h.trans quotient)
  constructor <;> linarith

end
end BrownErdosSos.Packing.Thin
