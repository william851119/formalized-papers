import KKEntropy.Higher
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace KKEntropy.Higher.Induced
open Finset Polynomial
open scoped Classical Polynomial
noncomputable section
variable {V : Type*}

/-- The monic degree-d polynomial at the intersection of the vertex
hyperplanes indexed by a d-set. -/
def point (t : V ↪ ℝ) (S : Finset V) : ℝ[X] := ∏ x∈S,(X-C (t x))

theorem point_monic (t : V ↪ ℝ) (S : Finset V) : (point t S).Monic := monic_prod_X_sub_C _ _

@[simp] theorem point_degree (t : V ↪ ℝ) (S : Finset V) : (point t S).natDegree=S.card := by simp [point]

@[simp] theorem point_vanishes (t : V ↪ ℝ) (S : Finset V) (x : V) :
    (point t S).eval (t x)=0 ↔ x∈S := by
  simp [point,eval_prod,prod_eq_zero_iff,sub_eq_zero,t.injective.eq_iff]

theorem point_injective (t : V ↪ ℝ) : Function.Injective (point t) := by
  intro S T eq
  ext x
  rw [←point_vanishes t S x,eq,point_vanishes]

/-- A polynomial vanishing on the distinct vertex parameters is divisible by
the product of their linear equations. -/
private theorem point_dvd (t : V ↪ ℝ) (S : Finset V) {p : ℝ[X]} (hp : p≠0)
    (zero : ∀ x∈S,p.eval (t x)=0) : point t S ∣ p := by
  let A := S.map t
  have le : A.val ≤ p.roots := Finset.val_le_iff_val_subset.mpr (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (show z∈S.map t from hz)
    exact (p.mem_roots hp).mpr (zero x hx))
  have div := (A.val.prod_X_sub_C_dvd_iff_le_roots hp).mpr le
  change (∏ z∈A,(X-C z)) ∣ p at div
  simpa [A,prod_map,point] using div

theorem generic_point (t : V ↪ ℝ) (S : Finset V) {p : ℝ[X]} (monic : p.Monic)
    (size : p.natDegree=S.card) :
    (∀ x∈S,p.eval (t x)=0) ↔ p=point t S := by
  constructor
  · intro zero
    exact eq_of_monic_of_dvd_of_natDegree_le (point_monic t S) monic (point_dvd t S monic.ne_zero zero)
      (by rw [size,point_degree])
  · rintro rfl x hx
    exact (point_vanishes ..).mpr hx

theorem not_too_many_hyperplanes (t : V ↪ ℝ) (S : Finset V) {p : ℝ[X]} (hp : p≠0)
    (zero : ∀ x∈S,p.eval (t x)=0) : S.card ≤ p.natDegree := by
  simpa using natDegree_le_of_dvd (point_dvd t S hp zero) hp

/-- The (d−1)-fold intersection is the affine line through the polynomial
X P_E with direction P_E. -/
def line (t : V ↪ ℝ) (E : Finset V) : Set ℝ[X] :=
  Set.range (fun b : ℝ => (X-C b)*point t E)

theorem line_intersection (t : V ↪ ℝ) (E : Finset V) (p : ℝ[X]) :
    p∈line t E ↔ p.Monic ∧ p.natDegree=E.card+1 ∧ ∀ x∈E,p.eval (t x)=0 := by
  constructor
  · rintro ⟨b,rfl⟩
    have h := monic_X_sub_C b
    refine ⟨h.mul (point_monic t E),by rw [natDegree_mul h.ne_zero (point_monic t E).ne_zero]; simp [Nat.add_comm],?_⟩
    intro x hx; simp [eval_mul,(point_vanishes t E x).mpr hx]
  · rintro ⟨mono,deg,zero⟩
    obtain ⟨q,eq⟩ := point_dvd t E mono.ne_zero zero
    have qm := (point_monic t E).of_mul_monic_left (eq ▸ mono)
    have qdeg : q.natDegree=1 := by
      rw [eq,natDegree_mul (point_monic t E).ne_zero qm.ne_zero,point_degree] at deg
      omega
    refine ⟨-q.coeff 0,?_⟩
    rw [eq,mul_comm (point t E),qm.eq_X_add_C qdeg]
    simp

theorem line_injective (t : V ↪ ℝ) : Function.Injective (line t) := by
  intro E D eq
  have sub {A B : Finset V} (h : line t A=line t B) : A⊆B := by
    intro a ha
    have mem : (X-C (t a+1))*point t B ∈ line t A := h ▸ ⟨_,rfl⟩
    have zero := ((line_intersection ..).mp mem).2.2 a ha
    simpa [eval_mul] using zero
  exact le_antisymm (sub eq) (sub eq.symm)

variable [DecidableEq V]
theorem point_on_face (t : V ↪ ℝ) (S : Finset V) {x : V} (hx : x∈S) :
    point t S∈line t (S.erase x) := by
  refine ⟨t x,?_⟩
  exact (mul_comm ..).trans (prod_erase_mul S (fun y => (X-C (t y):ℝ[X])) hx)

variable [Fintype V]
/-- Along the d incident colored lines, evaluation at the d vertices gives a
diagonal matrix with nonzero diagonal. -/
theorem directions_independent {d : ℕ} (t : V ↪ ℝ) (col : Coloring V d) {S : Finset V} (hS : S∈cliques col) :
    LinearIndependent ℝ (fun i : Fin d => point t (S.erase ((labels col hS) i).val)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a zero i
  let x := ((labels col hS) i).val
  have ev := congrArg (Polynomial.eval (t x)) zero
  simp only [eval_finsetSum,eval_smul,smul_eq_mul,eval_zero] at ev
  rw [sum_eq_single i] at ev
  · exact (mul_eq_zero.mp ev).resolve_right (fun h => (notMem_erase x S) ((point_vanishes ..).mp h))
  · intro j _ ji
    have ne : x ≠ ((labels col hS) j).val := fun eq => ji ((labels col hS).injective (Subtype.ext eq)).symm
    rw [(point_vanishes t _ x).mpr (mem_erase.mpr ⟨ne,((labels col hS) i).property⟩),mul_zero]
  · simp

/-- Distinct vertices always have distinct real parameters. -/
def parameters (V : Type*) [Fintype V] : V ↪ ℝ where
  toFun v := ((Fintype.equivFin V v).val : ℝ)
  inj' _ _ eq := (Fintype.equivFin V).injective (Fin.ext (Nat.cast_injective eq))

/-- The rainbow simplices form distinct multijoints of exactly the stated
families of colored lines. -/
theorem rainbow_configuration {d : ℕ} (col : Coloring V d) (t : V ↪ ℝ) :
    ((cliques col).image (point t)).card=(cliques col).card ∧
    (∀ i,((edges col i).image (line t)).card=(edges col i).card) ∧
    ∀ S (hS : S∈cliques col),
      (∀ i, let E := S.erase ((labels col hS) i).val
            E∈edges col i ∧ point t S∈line t E) ∧
      LinearIndependent ℝ (fun i : Fin d => point t (S.erase ((labels col hS) i).val)) := by
  refine ⟨card_image_of_injective _ (point_injective t),fun i => card_image_of_injective _ (line_injective t),?_⟩
  intro S hS
  refine ⟨fun i => ⟨(mem_edges ..).mpr ⟨?_,labels_color col hS i⟩,point_on_face t S ((labels col hS) i).property⟩,
    directions_independent t col hS⟩
  rw [card_erase_of_mem ((labels col hS) i).property,cliques_uniform col _ hS]

end
end KKEntropy.Higher.Induced
