import ColorfulKK.PlaneWedges
import ColorfulKK.StabilityScale

namespace ColorfulKK.Stability
open Real
noncomputable section

def pairCount (r : ℕ) := (r-1)^2 * (r*(r-2))

theorem pairCount_bound (r : ℕ) : pairCount r ≤ r^4 := by
  calc
    _ ≤ r^2 * (r*r) := by unfold pairCount; gcongr <;> omega
    _ = _ := by ring

theorem pairCount_pos {r : ℕ} (hr : 3 ≤ r) : 0 < pairCount r := by
  unfold pairCount
  have a : 0 < r-1 := by omega
  have b : 0 < r-2 := by omega
  have c : 0 < r := by omega
  positivity

theorem order_pairCount {I : Type*} [Fintype I] {r : ℕ} (hr : 3 ≤ r) (size : Fintype.card I=(r-1)^2) :
    Fintype.card I*(Fintype.card I-1)=pairCount r := by
  unfold pairCount
  rw [size]
  congr 1
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le hr
  subst r
  rw [show 3+n-1=n+2 by omega,show 3+n-2=n+1 by omega]
  have eq : (n+2)^2=(3+n)*(n+1)+1 := by ring
  omega

theorem scaled_bounds {r : ℕ} {ε D : ℝ} (s : Scale r ε) (zero : 0 ≤ D)
    (hD : D ≤ 10^6*(r:ℝ)^2*sqrt ε) :
    (2*D + sqrt ((4*((r:ℝ)-1)*ε)/2) < 1/(pairCount r:ℝ)) ∧
    ((wedgeCount r:ℝ)*(6*(D+16*ε)) + 3*((pairCount r:ℝ)*D) < 1) ∧
    ((pairCount r:ℝ)*D ≤ 10^6*(r:ℝ)^6*sqrt ε) ∧
    6*(D+16*ε) ≤ 7*10^6*(r:ℝ)^2*sqrt ε := by
  have cast := s.cast
  have pp : 0 < (pairCount r:ℝ) := Nat.cast_pos.mpr (pairCount_pos s.colors)
  have pairs : (pairCount r:ℝ) ≤ (r:ℝ)^4 := by exact_mod_cast pairCount_bound r
  have wedges : (wedgeCount r:ℝ) ≤ (r:ℝ)^6 := by exact_mod_cast wedgeCount_le r
  have ep := s.nonneg
  have root := sqrt_nonneg ε
  have rp : 1 ≤ (r:ℝ) := by linarith
  have r2 : 1 ≤ (r:ℝ)^2 := one_le_pow₀ rp
  have εr : ε ≤ (r:ℝ)^2*sqrt ε :=
    s.error_le_root.trans (le_mul_of_one_le_left root r2)
  have col : sqrt ((4*((r:ℝ)-1)*ε)/2) ≤ 2*(r:ℝ)*sqrt ε := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt ep]
    have h : (r:ℝ)-1 ≤ r^2 := by nlinarith [sq_nonneg ((r:ℝ)-1)]
    nlinarith [mul_le_mul_of_nonneg_right h ep]
  have order : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith [mul_nonneg (by positivity : 0 ≤ (r:ℝ)) (sub_nonneg.mpr rp)]
  have triangle : 6*(D+16*ε) ≤ 7*10^6*(r:ℝ)^2*sqrt ε := by linarith only [hD,εr,mul_nonneg (sq_nonneg (r:ℝ)) root]
  have edge : (pairCount r:ℝ)*D ≤ 10^6*(r:ℝ)^6*sqrt ε := by
    calc
      _ ≤ (r:ℝ)^4*(10^6*(r:ℝ)^2*sqrt ε) := mul_le_mul pairs hD zero (by positivity)
      _ = _ := by ring
  refine ⟨?_,?_,edge,triangle⟩
  · apply (lt_div_iff₀ pp).mpr
    calc
      _ ≤ (3*10^6*(r:ℝ)^2*sqrt ε) * (r:ℝ)^4 := by
        apply mul_le_mul _ pairs pp.le (by positivity)
        linarith [mul_le_mul_of_nonneg_right order root]
      _ = (3*10^6)*(sqrt ε*(r:ℝ)^6) := by ring
      _ < 1 := by linarith [s.power 6 (by decide)]
  · have a := mul_le_mul wedges triangle (by linarith : 0≤6*(D+16*ε)) (by positivity : 0≤(r:ℝ)^6)
    have b : (r:ℝ)^6*(7*10^6*(r:ℝ)^2*sqrt ε)=7*10^6*(sqrt ε*(r:ℝ)^8) := by ring
    rw [b] at a
    linarith [s.power 6 (by decide),s.tiny]

end
end ColorfulKK.Stability
