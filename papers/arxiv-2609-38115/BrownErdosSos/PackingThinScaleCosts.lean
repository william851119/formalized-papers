import BrownErdosSos.PackingThinScale

namespace BrownErdosSos.Packing.Thin
open Finset Filter
open scoped Topology Classical
noncomputable section

private theorem sampled_count {n j D a b : ℕ} {η ρ K H A : ℝ} (ap : 0≤A)
    (up : H≤A*(n:ℝ)^(a*j+b)) (n0 : 0<n) (ρ0 : 0<ρ) (η0 : 0<η) (η1 : η≤1/8)
    (regular : ρ*(n:ℝ)^a≤K) :
    H*(fraction η D K)^j ≤ A*(D/ρ)^j*(n:ℝ)^b := by
  obtain ⟨q0,qle⟩ := scale_fraction (D:=D) η0 η1 ρ0 n0 regular
  have u := mul_le_mul up (pow_le_pow_left₀ q0 qle j) (pow_nonneg q0 _) (by positivity)
  refine u.trans_eq ?_
  rw [pow_add,pow_mul,div_pow,div_pow,mul_pow]
  field_simp

def heavyConstant (k : ℕ) (A : ℕ→ℝ) (ρ : ℝ) :=
  ∑j∈Icc 3 k,(j:ℝ)*A j*(1/ρ)^j

def denseConstant (L D : ℕ) (B : ℕ→ℝ) (ρ : ℝ) :=
  ∑j∈Icc 1 L,(j:ℝ)*B j*(D/ρ)^j

theorem conflict_scale {n a t k C D : ℕ} {η ρ K J N : ℝ} {A F : ℕ→ℝ}
    (pos : 0<η) (es : η≤1/8) (rp : 0<ρ) (n0 : 0<n) (dp : 0<D) (cp : 0<C)
    (regular : ρ*(n:ℝ)^a≤K) (jp : 0≤J) (np : 0≤N)
    (layer : (n:ℝ)^t≤(2*t.factorial:ℝ)*N)
    (cost : heavyConstant k A ρ*(2*t.factorial:ℝ)*J≤η*C)
    (ap : ∀j∈Icc 3 k,0≤A j)
    (count : ∀j∈Icc 3 k,F j≤A j*(n:ℝ)^(a*j+t)) :
    (∑j∈Icc 3 k,(j:ℝ)*F j*(fraction η D K)^j/((C:ℝ)*(D:ℝ)^(j-1)))*J ≤ η*D*N := by
  have cc : (0:ℝ)<C := by exact_mod_cast cp
  have dd : (0:ℝ)<D := by exact_mod_cast dp
  have each (j : ℕ) (hj : j∈Icc 3 k) :
      j*F j*(fraction η D K)^j/((C:ℝ)*(D:ℝ)^(j-1)) ≤
        ((j:ℝ)*A j*(1/ρ)^j)*((D:ℝ)*(n:ℝ)^t/C) := by
    have h := sampled_count (D:=D) (ap j hj) (count j hj) n0 rp pos es regular
    have le := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) j))
      (by positivity : 0≤(C:ℝ)*(D:ℝ)^(j-1))
    refine le_trans (by simpa only [mul_assoc] using le) ?_
    have jpos := (mem_Icc.mp hj).1
    have exp : (D:ℝ)^j=D^(j-1)*D := by rw [←pow_succ]; congr 1; omega
    rw [div_pow,div_pow,one_pow,exp]
    exact le_of_eq (by field_simp)
  have total := sum_le_sum each
  rw [←sum_mul] at total
  change _≤heavyConstant k A ρ*((D:ℝ)*(n:ℝ)^t/C) at total
  refine (mul_le_mul_of_nonneg_right total jp).trans ?_
  have nonneg : 0≤heavyConstant k A ρ := sum_nonneg (fun j hj=>by have := ap j hj; positivity)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right layer nonneg) jp
  have f := mul_le_mul_of_nonneg_right cost np
  field_simp
  linarith only [h,f]

theorem dense_scale {n a t L D : ℕ} {η ρ K J N : ℝ} {B W : ℕ→ℝ}
    (pos : 0<η) (es : η≤1/8) (rp : 0<ρ) (n0 : 0<n) (tp : 0<t)
    (regular : ρ*(n:ℝ)^a≤K) (jp : 0≤J) (np : 0≤N)
    (layer : (n:ℝ)^t≤(2*t.factorial:ℝ)*N)
    (cost : denseConstant L D B ρ*(2*t.factorial:ℝ)*J≤η*D*n)
    (bp : ∀j∈Icc 1 L,0≤B j)
    (count : ∀j∈Icc 1 L,W j≤B j*(n:ℝ)^(a*j+t-1)) :
    (∑j∈Icc 1 L,(j:ℝ)*W j*(fraction η D K)^j)*J ≤ η*D*N := by
  have each (j : ℕ) (hj : j∈Icc 1 L) :
      j*W j*(fraction η D K)^j ≤ ((j:ℝ)*B j*(D/ρ)^j)*(n:ℝ)^(t-1) := by
    have c := count j hj
    rw [show a*j+t-1=a*j+(t-1) by omega] at c
    have h := sampled_count (D:=D) (bp j hj) c n0 rp pos es regular
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) j)]
  have total := sum_le_sum each
  rw [←sum_mul] at total
  change _≤denseConstant L D B ρ*(n:ℝ)^(t-1) at total
  refine (mul_le_mul_of_nonneg_right total jp).trans ?_
  have nn : (0:ℝ)<n := by exact_mod_cast n0
  have nprod : (n:ℝ)^(t-1)*n=(n:ℝ)^t := by rw [←pow_succ]; congr 1; omega
  have b0 : 0≤denseConstant L D B ρ := sum_nonneg (fun j hj=>by have := bp j hj; positivity)
  have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right layer b0) jp
  have f := mul_le_mul_of_nonneg_right cost np
  apply le_of_mul_le_mul_right (a:=(n:ℝ)) _ nn
  rw [show denseConstant L D B ρ*(n:ℝ)^(t-1)*J*n=denseConstant L D B ρ*J*((n:ℝ)^(t-1)*n) by ring,nprod]
  linarith only [l,f]

end
end BrownErdosSos.Packing.Thin
