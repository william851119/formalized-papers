import EmptyBoxes.SlabTally
import EmptyBoxes.Slabs

namespace EmptyBoxes
open Finset

/-- Tag the input, tally once, scan the counters, and emit the selected
points in their original order. The input may contain repeated points. -/
def filterSlab {α β : Type*} (tag : ℕ → α → ℕ) (emit : ℕ → ℕ → α → β)
    (b : ℕ) (xs : List α) : List β :=
  let k := xs.length/(b+1)+1
  match (chooseSlab k b (xs.map (tag k))).1 with
  | none => []
  | some j => (xs.filter (fun x => tag k x==j.val)).map (emit k j.val)

theorem filterSlab_spec {α β : Type*} (tag : ℕ → α → ℕ) (emit : ℕ → ℕ → α → β)
    (b : ℕ) (xs : List α) :
    let k := xs.length/(b+1)+1
    ∃ j : Fin k, filterSlab tag emit b xs=(xs.filter (fun x => tag k x==j.val)).map (emit k j.val)
      ∧ (filterSlab tag emit b xs).length≤b := by
  let k := xs.length/(b+1)+1
  have cap : (xs.map (tag k)).length<k*(b+1) := by
    rw [List.length_map,mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.succ_pos b)
  obtain ⟨j,hj,few,_⟩ := chooseSlab_correct k b _ cap
  have result : filterSlab tag emit b xs=(xs.filter (fun x => tag k x==j.val)).map (emit k j.val) := by
    change (match (chooseSlab k b (xs.map (tag k))).1 with | none => [] | some i => _) = _
    rw [hj]
  refine ⟨j,result,?_⟩
  rw [result,List.length_map]
  simpa [List.count_eq_length_filter,List.filter_map,Function.comp_def] using few

/-- Arithmetic-operation bound for the final list routine in the
indexed-array arithmetic model. Per input, both passes together use
at most eight arithmetic, index or comparison operations (one product
and integer quotient per tag). Initializing bins costs k, scanning
costs at most three per visited bin, and copying and rescaling one
point costs at most d+2. The constant includes setup and termination. -/
theorem slab_arithmetic_bound {α β : Type*} (tag : ℕ → α → ℕ) (emit : ℕ → ℕ → α → β)
    (d b : ℕ) (xs : List α) :
    let k := xs.length/(b+1)+1
    10+k+8*xs.length+3*(chooseSlab k b (xs.map (tag k))).2+
      (d+2)*(filterSlab tag emit b xs).length≤(d+24)*(xs.length+1) := by
  let k := xs.length/(b+1)+1
  have cap : (xs.map (tag k)).length<k*(b+1) := by
    rw [List.length_map,mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.succ_pos b)
  obtain ⟨_,_,_,work⟩ := chooseSlab_correct k b _ cap
  obtain ⟨j,result,_⟩ := filterSlab_spec tag emit b xs
  have few : (filterSlab tag emit b xs).length≤xs.length := by
    rw [result,List.length_map]
    exact List.length_filter_le ..
  have small : k≤xs.length+1 := Nat.add_le_add_right (Nat.div_le_self ..) _
  change 10+k+8*xs.length+3*(chooseSlab k b (xs.map (tag k))).2+
    (d+2)*(filterSlab tag emit b xs).length≤_
  nlinarith only [small,work,Nat.mul_le_mul_left (d+2) few]

open scoped Classical in
/-- Correctness on the actual point coordinates, using the same affine
map as the slab proof for Theorem 2. -/
theorem filterSlab_geometry {d : ℕ} (hd : 0<d) (b : ℕ) (xs : List (Point d))
    (cube : ∀ x∈xs,inCube x) :
    let output := filterSlab (slabTag hd) (slabExpand hd) b xs
    output.length≤b ∧ (∀ y∈output,inCube y) ∧
      dispersion output.toFinset≤((xs.length/(b+1)+1:ℕ):ℝ)*dispersion xs.toFinset := by
  let k := xs.length/(b+1)+1
  let output := filterSlab (slabTag hd) (slabExpand hd) b xs
  obtain ⟨j,result,few⟩ := filterSlab_spec (slabTag hd) (slabExpand hd) b xs
  have eq : output.toFinset=(xs.toFinset.filter (fun x=>slabTag hd k x=j.val)).image (slabExpand hd k j.val) := by
    dsimp [output]
    rw [result]
    ext y
    simp only [List.mem_toFinset,List.mem_map,List.mem_filter,beq_iff_eq,
      mem_image,mem_filter,List.mem_toFinset]
    rfl
  have ⟨unit,small⟩ := expand_slab hd (Nat.succ_pos _) j.isLt xs.toFinset (fun x hx => cube x (by simpa using hx))
  rw [←eq] at unit small
  exact ⟨few,fun y hy => unit y (by simpa [output] using hy),small⟩

end EmptyBoxes
