import VertexMinor.FairCorrelation

namespace VertexMinor.Bipartite
open Finset Matrix Module CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical Kronecker symmDiff
noncomputable section
variable {I J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

abbrev fairBits (T : Type*) [Fintype T] [DecidableEq T] :=
  iidBits (1/2) (by norm_num) (by norm_num) T

/-- Averaging over the left cross edges selects the kernel of the coefficient matrix
on the right cross edges. -/
theorem bilinear_mean (A : Matrix I J Bit) :
    (∑ x,(fairBits I).mass x * ∑ y,(fairBits J).mass y * character (x ⬝ᵥ A *ᵥ y)) =
      (1/2:ℝ)^A.rank := by
  let K := LinearMap.ker A.mulVecLin
  have dim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at dim
  change A.rank+Module.finrank Bit K=Fintype.card J at dim
  have counts : Fintype.card K*2^A.rank=Fintype.card (J→Bit) := by
    rw [Module.card_eq_pow_finrank (K:=Bit),ZMod.card,←pow_add,add_comm,dim,Fintype.card_fun,ZMod.card]
  have realCounts : (Fintype.card K:ℝ)*2^A.rank=(Fintype.card (J→Bit):ℝ) := by exact_mod_cast counts
  have q : (Fintype.card (J→Bit):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inner (y : J→Bit) : (∑ x,(fairBits I).mass x*character (x ⬝ᵥ A *ᵥ y)) =
      if y∈K then (1:ℝ) else 0 := by
    simp only [fairBits,Fair.half_mass,←mul_sum,Fair.dot_orthogonal]
    by_cases h : y∈K
    · have zero : A *ᵥ y=0 := h
      simp [h,zero]
    · have ne : A *ᵥ y≠0 := h
      simp [h,ne]
  calc _ = ∑ y,(fairBits J).mass y*∑ x,(fairBits I).mass x*character (x ⬝ᵥ A *ᵥ y) := by
           simp only [mul_sum]
           rw [sum_comm]
           exact sum_congr rfl fun y _=>sum_congr rfl fun x _=>mul_left_comm ..
       _ = (1/(Fintype.card (J→Bit):ℝ))*Fintype.card K := by
           simp_rw [inner]
           simp only [fairBits,Fair.half_mass,←mul_sum]
           congr 1
           simp [Fintype.card_subtype]
       _ = _ := by
           rw [div_pow,one_pow]
           field_simp
           linarith

def rectangularToggle (M : Matrix D D Bit) (x : I×D→Bit) (y : J×D→Bit) (e : I×J) : Bit :=
  (fun i=>x (e.1,i)) ⬝ᵥ (M *ᵥ fun j=>y (e.2,j))

omit [DecidableEq I] [DecidableEq J] [DecidableEq D] in
theorem rectangular_character (a : I×J→Bit) (M : Matrix D D Bit) (x : I×D→Bit) (y : J×D→Bit) :
    a ⬝ᵥ rectangularToggle M x y = x ⬝ᵥ ((Matrix.of (Function.curry a) ⊗ₖ M) *ᵥ y) := by
  simp only [rectangularToggle,dotProduct,mulVec,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.of_apply,Function.curry_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  exact sum_congr rfl fun j _=>sum_congr rfl fun v _=>by ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq D] in
theorem rectangular_sub (M N : Matrix D D Bit) (x : I×D→Bit) (y : J×D→Bit) :
    rectangularToggle M x y + rectangularToggle N x y = rectangularToggle (M-N) x y := by
  funext e
  simp only [Pi.add_apply,rectangularToggle,sub_mulVec,dotProduct_sub,CharTwo.sub_eq_add]

theorem rectangular_correlation (a : I×J→Bit) (ha : a≠0) (S T : Finset D)
    (M : Matrix S S Bit) (N : Matrix T T Bit) (uM : IsUnit M) (uN : IsUnit N) :
    (∑ x,(fairBits (I×D)).mass x * ∑ y,(fairBits (J×D)).mass y *
      character (a ⬝ᵥ (rectangularToggle (Fair.pad S M) x y+rectangularToggle (Fair.pad T N) x y))) ≤
      (1/2:ℝ)^(S ∆ T).card := by
  simp only [rectangular_sub,rectangular_character,bilinear_mean,rank_kronecker]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have ne : Matrix.of (Function.curry a) ≠ 0 := by
    intro zero
    exact ha (funext fun ⟨i,j⟩=>congrFun (congrFun zero i) j)
  have pos : 1≤(Matrix.of (Function.curry a)).rank := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro zero
    let A := Matrix.of (Function.curry a)
    have range : LinearMap.range A.mulVecLin=⊥ := Submodule.finrank_eq_zero.mp zero
    apply ne
    apply Matrix.ext_of_mulVec_single
    intro j
    change A.mulVecLin (Pi.single j 1)=_
    rw [LinearMap.range_eq_bot.mp range]
    ext i
    simp [Matrix.col]
  have count : (S ∆ T).card=(S\T).card+(T\S).card :=
    card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ h k=>(mem_sdiff.mp h).2 (mem_sdiff.mp k).1))
  rw [count]
  exact (Fair.pivot_difference_rank S T M N uM uN).trans (Nat.le_mul_of_pos_left _ pos)

end
end VertexMinor.Bipartite
