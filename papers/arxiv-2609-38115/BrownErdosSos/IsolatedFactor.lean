import BrownErdosSos.MomentExpansion

namespace BrownErdosSos
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype A] in
/-- An isolated centered factor makes the expectation of the whole
product zero, even if all the other factors depend on each other. -/
theorem isolated_product (p : ℝ) (hp : 0≤p) (hq : p≤1) (D : A→Finset I)
    (X : A→(I→Bit)→ℝ) (readX : ∀a,DependsOn (D a) (X a))
    (center : ∀a,mean (iidBits p hp hq I) (X a)=0)
    {q : ℕ} (f : Fin q→A) (j : Fin q) (isolated : ∀i,i≠j→Disjoint (D (f j)) (D (f i))) :
    mean (iidBits p hp hq I) (fun x=>∏i,X (f i) x)=0 := by
  classical
  let S := univ.erase j
  let T := S.biUnion fun i=>D (f i)
  let G (x : I→Bit) := ∏i∈S,X (f i) x
  have apart : Disjoint (D (f j)) T := by
    apply disjoint_left.mpr
    intro i left right
    obtain ⟨k,hk,mem⟩ := mem_biUnion.mp right
    exact disjoint_left.mp (isolated k (ne_of_mem_erase hk)) left mem
  have read : DependsOn T G := by
    intro x y equal
    apply prod_congr rfl
    intro k hk
    exact readX (f k) x y fun i hi=>equal i (mem_biUnion.mpr ⟨k,hk,hi⟩)
  have factor (x : I→Bit) : (∏i,X (f i) x)=X (f j) x*G x :=
    (mul_prod_erase _ _ (mem_univ j)).symm
  simp only [factor,mean_independent p hp hq apart (readX (f j)) read,center,zero_mul]

/-- Counting surviving tuples bounds every moment by a deterministic quantity. -/
theorem dependent_moment (p : ℝ) (hp : 0≤p) (hq : p≤1) (D : A→Finset I)
    (X : A→(I→Bit)→ℝ) (readX : ∀a,DependsOn (D a) (X a))
    (center : ∀a,mean (iidBits p hp hq I) (X a)=0) (bounded : ∀a x,|X a x|≤1)
    (q : ℕ) (survivors : Finset (Fin q→A))
    (outside : ∀f,f∉survivors → ∃j,∀i,i≠j→Disjoint (D (f j)) (D (f i))) :
    mean (iidBits p hp hq I) (fun x=>(∑a,X a x)^q)≤survivors.card := by
  apply moment_count _ _ _ bounded
  intro f hf
  obtain ⟨j,hj⟩ := outside f hf
  exact isolated_product p hp hq D X readX center f j hj

end
end BrownErdosSos
