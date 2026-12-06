import Nikodym.Transversal

/-! Simultaneous graph-plane description of the successive transversal cuts in §3.4. -/

namespace Nikodym
open MvPolynomial
noncomputable section

variable {K A : Type*} [Field K] [Fintype K] (E : Type*) [Field E] [Algebra K E] {k : ℕ}

private theorem frobenius_root_iff (x : E) : x^(Fintype.card K)-x = 0 ↔
    ∃ b : K, algebraMap K E b = x := by
  classical
  let p : Polynomial K := Polynomial.X ^ Fintype.card K - Polynomial.X
  have roots : p.roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X _
  have count : p.roots.card = p.natDegree := by
    rw [roots,FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    simp
  constructor
  · intro hx
    have mem : x ∈ (p.map (algebraMap K E)).roots := by
      apply (Polynomial.mem_roots_map_of_injective (algebraMap K E).injective
        (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card)).mpr
      simpa [p] using hx
    rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree (algebraMap K E).injective count,
      Multiset.mem_map] at mem
    obtain ⟨b,_,hb⟩ := mem
    exact ⟨b,hb⟩
  · rintro ⟨b,rfl⟩
    rw [← map_pow,FiniteField.pow_card,sub_self]

/-- Each zero of the transversal belongs to a plane with the prescribed slope
and an intercept in the original finite field, even over an infinite extension. -/
theorem slopeTransversal_zero_iff (S : Finset A) (red : A → K) (i : Fin k)
    (p : Fin (k+1) → E) :
    eval p (slopeTransversal E S red i) = 0 ↔
      ∃ z ∈ S, ∃ b : K, p i.succ = algebraMap K E (red z)*p 0 + algebraMap K E b := by
  classical
  simp only [slopeTransversal,map_prod,map_sub,map_pow,map_mul,eval_X,eval_C,Finset.prod_eq_zero_iff,
    frobenius_root_iff E]
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  exact exists_congr fun b ↦ by constructor <;> intro h <;> linear_combination -h

/-- Coordinates already cut out have a fixed slope/intercept choice. The remaining
coordinates and the first coordinate give parameters for this graph plane. -/
def digitGraphPlane (U : Finset (Fin k)) (a b : Fin k → K) : Set (Fin (k+1) → E) :=
  {p | ∀ j ∈ U, p j.succ = algebraMap K E (a j)*p 0 + algebraMap K E (b j)}

omit [Fintype K] in
@[simp] theorem digitGraphPlane_empty (a b : Fin k → K) :
    digitGraphPlane E ∅ a b = Set.univ := by ext; simp [digitGraphPlane]

omit [Fintype K] in
/-- After the last cut a branch is the completed line with its chosen slopes and intercepts. -/
theorem digitGraphPlane_univ (a b : Fin k → K) :
    digitGraphPlane E Finset.univ a b =
      Set.range (fun t : E ↦ Fin.cons t fun j ↦ algebraMap K E (a j)*t + algebraMap K E (b j)) := by
  ext p
  constructor
  · intro h
    refine ⟨p 0,funext (fun j ↦ Fin.cases rfl (fun i ↦ ?_) j)⟩
    exact (h i (Finset.mem_univ _)).symm
  · rintro ⟨t,rfl⟩ i _
    simp

def digitGraphCoordinates (U : Finset (Fin k)) (a b : Fin k → K) :
    digitGraphPlane E U a b ≃ E × ({j // j ∉ U} → E) where
  toFun p := (p.val 0,fun j ↦ p.val j.val.succ)
  invFun v := ⟨Fin.cases v.1 (fun j ↦ if hj : j ∈ U then
    algebraMap K E (a j)*v.1 + algebraMap K E (b j) else v.2 ⟨j,hj⟩),
    fun j hj ↦ by simp [hj]⟩
  left_inv p := by
    apply Subtype.ext
    funext j
    refine Fin.cases (by simp) (fun i ↦ ?_) j
    by_cases hi : i ∈ U
    · simpa [hi] using (p.property i hi).symm
    · simp [hi]
  right_inv v := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]

/-- Intersecting any graph plane from earlier coordinates with the next
transversal is exactly the union of the planes obtained by adding its equation. -/
theorem digitGraphPlane_cut (U : Finset (Fin k)) (a b : Fin k → K) (i : Fin k) (hi : i ∉ U)
    (S : Finset A) (red : A → K) (p : Fin (k+1) → E) :
    p ∈ digitGraphPlane E U a b ∧ eval p (slopeTransversal E S red i) = 0 ↔
      ∃ z ∈ S, ∃ c : K, p ∈ digitGraphPlane E (insert i U) (Function.update a i (red z)) (Function.update b i c) := by
  classical
  rw [slopeTransversal_zero_iff]
  constructor
  · rintro ⟨old,z,hz,c,fresh⟩
    refine ⟨z,hz,c,fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · simpa using fresh
    · simpa [Function.update_of_ne (ne_of_mem_of_not_mem h hi)] using old j h
  · rintro ⟨z,hz,c,all⟩
    refine ⟨fun j hj ↦ ?_, z,hz,c,?_⟩
    · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using all j (Finset.mem_insert_of_mem hj)
    · simpa using all i (Finset.mem_insert_self ..)

/-- Over an infinite extension every previous graph plane contains points outside
the fresh transversal. Thus no previous plane survives an additional cut intact. -/
theorem digitGraphPlane_cut_proper [Infinite E] (U : Finset (Fin k)) (a b : Fin k → K) (i : Fin k)
    (hi : i ∉ U) (S : Finset A) (red : A → K) :
    ∃ p ∈ digitGraphPlane E U a b, eval p (slopeTransversal E S red i) ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (Finset.univ.image (algebraMap K E))
  let p : Fin (k+1) → E := Fin.cases (0 : E) (fun j ↦ if j = i then x else algebraMap K E (b j))
  refine ⟨p,fun j hj ↦ ?_,?_⟩
  · simp [p,ne_of_mem_of_not_mem hj hi]
  · intro h
    obtain ⟨z,_,c,hc⟩ := (slopeTransversal_zero_iff E S red i p).mp h
    have eq : x = algebraMap K E c := by simpa [p] using hc
    exact hx (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,eq.symm⟩)

end
end Nikodym
