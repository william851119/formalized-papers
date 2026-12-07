import ConvexHoles.PoleInterpolation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ConvexHoles
open Submodule
open scoped Classical
noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The one-point basis of y²+y=x³+x, indexed by pole order.
The order one is a gap. -/
def ellipticBasis (x y : A) (n : ℕ) : A :=
  if n % 2=0 then x^(n/2) else if n=1 then 0 else x^((n-3)/2)*y

@[simp] theorem elliptic_even (x y : A) (j : ℕ) :
    ellipticBasis x y (2*j)=x^j := by simp [ellipticBasis]
@[simp] theorem elliptic_odd (x y : A) (j : ℕ) :
    ellipticBasis x y (2*j+3)=x^j*y := by
  have a : (2*j+3)%2=1 := by omega
  have b : 2*j+3≠1 := by omega
  simp [ellipticBasis,a,b]
@[simp] theorem elliptic_one (x y : A) : ellipticBasis x y 1=0 := by simp [ellipticBasis]

private theorem valid_weight {n : ℕ} (h : n≠1) :
    (∃ i, n=2*i) ∨ (∃ i,n=2*i+3) := by
  by_cases ev : n%2=0
  · exact Or.inl ⟨n/2,by omega⟩
  · exact Or.inr ⟨(n-3)/2,by omega⟩

theorem elliptic_leading (x y : A) (eq : y^2+y=x^3+x) {a b : ℕ}
    (ha : a≠1) (hb : b≠1) :
    ellipticBasis x y a*ellipticBasis x y b-ellipticBasis x y (a+b) ∈
      poleSpan K (ellipticBasis x y) (a+b) := by
  rcases valid_weight ha with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases valid_weight hb with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [show 2*i+2*j=2*(i+j) by omega]
    simp [pow_add]
  · rw [show 2*i+(2*j+3)=2*(i+j)+3 by omega]
    simp [pow_add,mul_assoc]
  · rw [show 2*i+3+2*j=2*(i+j)+3 by omega]
    rw [elliptic_odd,elliptic_even,elliptic_odd,pow_add]
    convert (poleSpan K (ellipticBasis x y) (2*(i+j)+3)).zero_mem using 1
    ring
  · let n := (2*i+3)+(2*j+3)
    have low (a : ℕ) (ha : a<n) : ellipticBasis x y a∈poleSpan K (ellipticBasis x y) n :=
      subset_span ⟨a,ha,rfl⟩
    have p := low (2*(i+j+1)) (by dsimp [n]; omega)
    have q := low (2*(i+j)+3) (by dsimp [n]; omega)
    rw [elliptic_even] at p
    rw [elliptic_odd] at q
    change _∈poleSpan K (ellipticBasis x y) n
    convert (poleSpan K (ellipticBasis x y) n).sub_mem p q using 1
    rw [show (2*i+3)+(2*j+3)=2*(i+j+3) by omega,elliptic_even,elliptic_odd,elliptic_odd]
    simp only [pow_add,pow_one]
    linear_combination (x^i*x^j)*eq

/-- The span of the pole basis contains every polynomial expression in x,y
and is closed under multiplication by the Weierstrass equation. -/
def ellipticSpan (x y : A) (eq : y^2+y=x^3+x) : Subalgebra K A := by
  let W := span K (Set.range (ellipticBasis x y))
  have elem (i : ℕ) : ellipticBasis x y i∈W := subset_span (Set.mem_range_self i)
  have mult (i j : ℕ) : ellipticBasis x y i*ellipticBasis x y j∈W := by
    by_cases e : i=1
    · simp [e]
    by_cases e' : j=1
    · simp [e']
    have hx := elliptic_leading (K:=K) x y eq e e'
    have grow : poleSpan K (ellipticBasis x y) (i+j)≤W :=
      Submodule.span_mono (Set.image_subset_range _ _)
    exact (W.sub_mem_iff_left (elem _)).mp (grow hx)
  have one : (1:A)∈W := by simpa [ellipticBasis] using elem 0
  exact {
    carrier := W
    mul_mem' := by
      intro a b ha hb
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        induction hb using Submodule.span_induction with
        | mem b hb => obtain ⟨j,rfl⟩ := hb; exact mult i j
        | zero => simp
        | add b c _ _ h1 h2 => simpa [mul_add] using W.add_mem h1 h2
        | smul c b _ h => simpa [mul_smul_comm] using W.smul_mem c h
      | zero => simp
      | add a a' _ _ h1 h2 => simpa [add_mul] using W.add_mem h1 h2
      | smul c a _ h => simpa [smul_mul_assoc] using W.smul_mem c h
    one_mem' := one
    add_mem' := W.add_mem
    zero_mem' := W.zero_mem
    algebraMap_mem' := fun c => by simpa [Algebra.smul_def] using W.smul_mem c one }

theorem elliptic_mem_span (x y : A) (eq : y^2+y=x^3+x) (n : ℕ) :
    ellipticBasis x y n ∈ ellipticSpan (K:=K) x y eq := Submodule.subset_span (Set.mem_range_self n)

theorem elliptic_interpolates [FiniteDimensional K A] (x y : A) (eq : y^2+y=x^3+x)
    (full : ellipticSpan (K:=K) x y eq=⊤) :
    poleSpan K (ellipticBasis x y) (Module.finrank K A+2)=⊤ := by
  have w : span K (Set.range (ellipticBasis x y))=⊤ := by
    change (ellipticSpan (K:=K) x y eq).toSubmodule=⊤
    rw [full]; rfl
  simpa using pole_interpolation (K:=K) (ellipticBasis x y) {1}
    (by intro i h; obtain rfl : i=1 := Finset.mem_singleton.mp h; exact elliptic_one x y)
    (by intro i j hi hj; exact elliptic_leading _ _ eq (by simpa using hi) (by simpa using hj)) w

end
end ConvexHoles
