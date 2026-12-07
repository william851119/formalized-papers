import EmptyBoxes.Online
import EmptyBoxes.SlabBudget

namespace EmptyBoxes
open Finset

def pointOfVector {d : ℕ} (v : Vector ℚ d) : Point d := fun i => (v[i.val]:ℝ)

/-- Translate the original rational vector, then expand the inset cube. -/
def adjustedVector {d : ℕ} (p : Fin d → ℕ) (r : Fin (d+1)) (v : Vector ℚ d) : Vector ℚ d :=
  Vector.ofFn fun i =>
    let c := 1/(p i:ℚ)
    (v[i.val]+2*r.val/((p i:ℚ)*(p i-1))-c)/(1-c)

def vectorInCube {d : ℕ} (v : Vector ℚ d) : Prop := ∀ i : Fin d, 0≤v[i.val] ∧ v[i.val]≤1

instance {d : ℕ} (v : Vector ℚ d) : Decidable (vectorInCube v) := inferInstanceAs
  (Decidable (∀ i : Fin d, 0≤v[i.val] ∧ v[i.val]≤1))

def preparedVectors {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (s : ℕ) : List (Vector ℚ d) :=
  ((List.finRange (d+1)).flatMap fun r => (emittedVectors p hp s).map (adjustedVector p r)).filter
    (fun v => decide (vectorInCube v))

theorem pointOfVector_cube {d : ℕ} (v : Vector ℚ d) : inCube (pointOfVector v) ↔ vectorInCube v := by
  constructor <;> intro h i <;> specialize h i <;>
    change _ ∧ _ at h <;> dsimp [pointOfVector] at * <;> exact_mod_cast h

theorem pointOfVector_adjust {d : ℕ} (p : Fin d → ℕ) (r : Fin (d+1)) (v : Vector ℚ d) :
    pointOfVector (adjustedVector p r v)=expandInset p (fun i => pointOfVector v i+gridShift (p i) r.val) := by
  funext i
  simp [pointOfVector,adjustedVector,expandInset,gridShift]

open scoped Classical in
theorem preparedVectors_set {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (s : ℕ) :
    ((preparedVectors p hp s).map pointOfVector).toFinset=
      rescaledPoints p ((inputIndices p s).image (halton p hp)) := by
  ext x
  simp only [List.mem_toFinset,List.mem_map,preparedVectors,List.mem_filter,
    List.mem_flatMap,List.mem_finRange,true_and,decide_eq_true_eq,rescaledPoints,mem_filter,
    mem_image,translatedPoints,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨⟨r,v,mem,rfl⟩,unit⟩,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (emittedVectors_mem p hp s v).mp mem
    have cast : pointOfVector (radicalVector p hp u)=halton p hp u := by
      funext i; simp [pointOfVector,radicalVector,halton]
    refine ⟨⟨_,⟨r,_,⟨u,hu,rfl⟩,rfl⟩,?_⟩,(pointOfVector_cube _).mpr unit⟩
    rw [pointOfVector_adjust,cast]
  · rintro ⟨⟨_,⟨r,_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩,unit⟩
    let v := radicalVector p hp u
    have cast : pointOfVector v=halton p hp u := by funext i; simp [v,pointOfVector,radicalVector,halton]
    have eq := pointOfVector_adjust p r v
    rw [cast] at eq
    refine ⟨_,⟨⟨r,v,(emittedVectors_mem p hp s v).mpr ⟨u,hu,rfl⟩,rfl⟩,?_⟩,eq⟩
    exact (pointOfVector_cube _).mp (eq ▸ unit)

theorem preparedVectors_length {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (s : ℕ)
    (hg : 16≤∏ i,p i) :
    ((preparedVectors p hp s).length:ℝ)≤((d:ℝ)+1)*(900*Real.log ((∏ i,p i:ℕ):ℝ))*budget (∏ i,p i) s := by
  let g := ∏ i,p i
  have num : (preparedVectors p hp s).length≤(d+1)*(emittedVectors p hp s).length := by
    apply List.length_filter_le .. |>.trans
    simp [List.length_flatMap,List.map_const']
  rw [emittedVectors_length] at num
  have pre := (preprocess_spec p hg).1
  change ((preprocess p).card:ℝ)≤900*(g:ℝ)^3*Real.log g at pre
  have cnt : ((preparedVectors p hp s).length:ℝ)≤((d:ℝ)+1)*(preprocess p).card*(2*s*(g:ℝ)^8) := by
    exact_mod_cast num.trans_eq (by dsimp [g]; ring)
  have factor : (0:ℝ)≤((d:ℝ)+1)*(2*s*(g:ℝ)^8) := by positivity
  change _≤((d:ℝ)+1)*(900*Real.log g)*(budget g s:ℝ)
  simp only [budget,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  nlinarith only [cnt,mul_le_mul_of_nonneg_right pre factor]

end EmptyBoxes
