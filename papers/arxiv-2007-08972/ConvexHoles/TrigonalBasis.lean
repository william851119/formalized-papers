import ConvexHoles.PoleInterpolation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ConvexHoles
open Submodule
open scoped Classical
noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The ordinary genus-two pole semigroup has gaps one and two. The
basis above those gaps consists of powers of u times one of 1,v,w. -/
def trigonalBasis (u v w : A) (n : ℕ) : A :=
  if n%3=0 then u^(n/3) else if n<3 then 0 else
  if n%3=1 then u^((n-4)/3)*v else u^((n-5)/3)*w

@[simp] theorem trigonal_u (u v w : A) (j : ℕ) : trigonalBasis u v w (3*j)=u^j := by simp [trigonalBasis]
@[simp] theorem trigonal_v (u v w : A) (j : ℕ) : trigonalBasis u v w (3*j+4)=u^j*v := by
  have h : (3*j+4)%3=1 := by omega
  simp [trigonalBasis,h,show ¬3*j+4<3 by omega]
@[simp] theorem trigonal_w (u v w : A) (j : ℕ) : trigonalBasis u v w (3*j+5)=u^j*w := by
  have h : (3*j+5)%3=2 := by omega
  simp [trigonalBasis,h,show ¬3*j+5<3 by omega]

def TrigonalRelations (u v w : A) : Prop :=
  v^2-u*w=u+v ∧ v*w-u^3=u+w+u^2+u*v ∧ w^2-u^2*v=u+w+u*v+u*w

private theorem weight_cases {n : ℕ} (h : n ∉ ({1,2} : Finset ℕ)) :
    (∃i,n=3*i) ∨ (∃i,n=3*i+4) ∨ (∃i,n=3*i+5) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  by_cases a : n%3=0
  · exact Or.inl ⟨n/3,by omega⟩
  · by_cases b : n%3=1
    · exact Or.inr (Or.inl ⟨(n-4)/3,by omega⟩)
    · exact Or.inr (Or.inr ⟨(n-5)/3,by omega⟩)

theorem trigonal_leading (u v w : A) (rel : TrigonalRelations u v w) {a b : ℕ}
    (ha : a∉({1,2}:Finset ℕ)) (hb : b∉({1,2}:Finset ℕ)) :
    trigonalBasis u v w a*trigonalBasis u v w b-trigonalBasis u v w (a+b) ∈
      poleSpan K (trigonalBasis u v w) (a+b) := by
  let B := trigonalBasis u v w
  let W := poleSpan K B
  have elem {i n : ℕ} (hi : i<n) : B i∈W n := subset_span ⟨i,hi,rfl⟩
  have U (i n : ℕ) (h : 3*i<n) : u^i∈W n := by simpa [B] using elem h
  have V (i n : ℕ) (h : 3*i+4<n) : u^i*v∈W n := by simpa [B] using elem h
  have W' (i n : ℕ) (h : 3*i+5<n) : u^i*w∈W n := by simpa [B] using elem h
  have product (i j a b n : ℕ) (h : 3*i+a+(3*j+b)=n) :
      B (3*i+a)*B (3*j+b)-B n ∈ W n ↔ B (3*j+b)*B (3*i+a)-B n ∈ W n := by
    rw [mul_comm]
  have vv (i j : ℕ) : B (3*i+4)*B (3*j+4)-B (3*i+4+(3*j+4)) ∈ W (3*i+4+(3*j+4)) := by
    let n := 3*i+4+(3*j+4)
    have m := (W n).add_mem (U (i+j+1) n (by dsimp [n]; omega)) (V (i+j) n (by dsimp [n]; omega))
    convert m using 1
    rw [show 3*i+4+(3*j+4)=3*(i+j+1)+5 by omega]
    simp only [B,trigonal_v,trigonal_w,pow_add,pow_one]
    linear_combination (u^i*u^j)*rel.1
  have vw (i j : ℕ) : B (3*i+4)*B (3*j+5)-B (3*i+4+(3*j+5)) ∈ W (3*i+4+(3*j+5)) := by
    let n := 3*i+4+(3*j+5)
    have h1 := (W n).add_mem (U (i+j+1) n (by dsimp [n]; omega)) (W' (i+j) n (by dsimp [n]; omega))
    have h2 := (W n).add_mem (U (i+j+2) n (by dsimp [n]; omega)) (V (i+j+1) n (by dsimp [n]; omega))
    convert (W n).add_mem h1 h2 using 1
    rw [show 3*i+4+(3*j+5)=3*(i+j+3) by omega]
    simp only [B,trigonal_v,trigonal_w,trigonal_u,pow_add,pow_one]
    linear_combination (u^i*u^j)*rel.2.1
  have ww (i j : ℕ) : B (3*i+5)*B (3*j+5)-B (3*i+5+(3*j+5)) ∈ W (3*i+5+(3*j+5)) := by
    let n := 3*i+5+(3*j+5)
    have h1 := (W n).add_mem (U (i+j+1) n (by dsimp [n]; omega)) (W' (i+j) n (by dsimp [n]; omega))
    have h2 := (W n).add_mem (V (i+j+1) n (by dsimp [n]; omega)) (W' (i+j+1) n (by dsimp [n]; omega))
    convert (W n).add_mem h1 h2 using 1
    rw [show 3*i+5+(3*j+5)=3*(i+j+2)+4 by omega]
    simp only [B,trigonal_v,trigonal_w,pow_add,pow_one]
    linear_combination (u^i*u^j)*rel.2.2
  rcases weight_cases ha with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases weight_cases hb with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [show 3*i+3*j=3*(i+j) by omega]
    simp [pow_add]
  · rw [show 3*i+(3*j+4)=3*(i+j)+4 by omega]
    simp [pow_add,mul_assoc]
  · rw [show 3*i+(3*j+5)=3*(i+j)+5 by omega]
    simp [pow_add,mul_assoc]
  · rw [show 3*i+4+3*j=3*(i+j)+4 by omega,trigonal_v,trigonal_u,trigonal_v,pow_add]
    convert (W (3*(i+j)+4)).zero_mem using 1; ring
  · exact vv i j
  · exact vw i j
  · rw [show 3*i+5+3*j=3*(i+j)+5 by omega,trigonal_w,trigonal_u,trigonal_w,pow_add]
    convert (W (3*(i+j)+5)).zero_mem using 1; ring
  · rw [mul_comm (trigonalBasis u v w (3*i+5)),add_comm (3*i+5)]; exact vw j i
  · exact ww i j

end
end ConvexHoles
