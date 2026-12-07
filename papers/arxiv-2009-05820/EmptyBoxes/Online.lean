import EmptyBoxes.AlgorithmCost

namespace EmptyBoxes
open Finset

/-- Exact rational coordinates, stored as an array with a checked dimension. -/
def radicalVector {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (m : ℕ) : Vector ℚ d :=
  Vector.ofFn (fun i => radical (p i) (hp i).one_lt m)

/-- Materializing the new vector allows the following increment to reuse every
updated coordinate. -/
def nextVector {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime)
    (m : ℕ) (v : Vector ℚ d) : Vector ℚ d :=
  Vector.ofFn (fun i => v[i.val]+(increment (p i) (hp i).one_lt m).1)

theorem nextVector_correct {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (m : ℕ) :
    nextVector p hp m (radicalVector p hp m)=radicalVector p hp (m+1) := by
  apply Vector.ext
  intro j hj
  simp [nextVector,radicalVector,increment_correct]

def vectorBlock {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime)
    (m : ℕ) (v : Vector ℚ d) : ℕ → List (Vector ℚ d)
  | 0 => []
  | L+1 => v::vectorBlock p hp (m+1) (nextVector p hp m v) L

theorem vectorBlock_values {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (m L : ℕ) :
    vectorBlock p hp m (radicalVector p hp m) L =
      (List.range L).map (fun j => radicalVector p hp (m+j)) := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih =>
    simp only [vectorBlock,nextVector_correct,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,add_zero,ih]
    congr 1
    apply List.map_congr_left
    intro j _
    congr 1
    omega

/-- Stream the output blocks. Repeated coordinates may be emitted without a
duplicate-removal pass. The membership theorem identifies the represented set. -/
def emittedVectors {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (s : ℕ) : List (Vector ℚ d) :=
  ((cachedStarts p).sort).flatMap (fun x => vectorBlock p hp (s*x) (radicalVector p hp (s*x)) (2*s*(∏ i,p i)^8))

theorem emittedVectors_mem {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (s : ℕ) (v : Vector ℚ d) :
    v∈emittedVectors p hp s ↔ ∃ m∈inputIndices p s, radicalVector p hp m=v := by
  simp only [emittedVectors,List.mem_flatMap,Finset.mem_sort,cachedStarts_eq,vectorBlock_values,
    List.mem_map,List.mem_range,inputIndices,mem_image,mem_product,mem_range,Prod.exists]
  constructor
  · rintro ⟨x,hx,j,hj,eq⟩
    exact ⟨s*x+j,⟨x,j,⟨hx,hj⟩,rfl⟩,eq⟩
  · rintro ⟨m,⟨x,j,⟨hx,hj⟩,rfl⟩,eq⟩
    exact ⟨x,hx,j,hj,eq⟩

theorem emittedVectors_length {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (s : ℕ) :
    (emittedVectors p hp s).length=(preprocess p).card*(2*s*(∏ i,p i)^8) := by
  simp [emittedVectors,vectorBlock_values,cachedStarts_eq,List.length_flatMap]

/-- A digit visit has bounded arithmetic cost, including modulus, division and
the update of the cached rational coordinate. Even if one regenerates the
coordinate vectors for each of the d+1 translates, the full-budget work bound
is dimension-only preprocessing plus linear work in d times the point budget. -/
theorem algorithm_work {d b : ℕ} (hd : 3≤d) (hb : 0<b) :
    let p := basePrime d
    let m := 2*(∏ i,p i)^11
    let s := (b+1)/(budgetFactor d*m)+1
    (preprocessingProbes p:ℝ)+((d:ℝ)+1)*coordinateVisits p (basePrime_prime d) s ≤
      20258*(d:ℝ)^(187*d)+516*d*b := by
  let p := basePrime d
  let g := ∏ i,p i
  let m := 2*g^11
  let s := (b+1)/(budgetFactor d*m)+1
  have hsmall : 3^d≤g := by
    have a := prod_le_prod' (s:=univ) (fun (i : Fin d) _ => (show 3≤p i by have := basePrime_large hd i; dsimp [p]; omega))
    simpa only [prod_const,card_univ,Fintype.card_fin] using a
  have hg : 16≤g := (show 16≤3^3 by decide).trans ((Nat.pow_le_pow_right (by decide) hd).trans hsmall)
  have hs : 0<s := Nat.succ_pos _
  have bu : budget g s = budgetScale d m b := by dsimp [budget,budgetScale,m,s]; ring
  have visits := coordinateVisits_bound p (basePrime_prime d) hs hg
  change (coordinateVisits p (basePrime_prime d) s:ℝ)≤6*d*(900*Real.log (g:ℝ))*budget g s at visits
  rw [bu] at visits
  have trans := translated_work_bound hd b
  have lower : (0:ℝ)≤d := Nat.cast_nonneg d
  have online : ((d:ℝ)+1)*coordinateVisits p (basePrime_prime d) s ≤
      258*d*((b:ℝ)+1+(d:ℝ)^(37*d)) := by
    calc _ ≤ ((d:ℝ)+1)*(6*d*(900*Real.log (g:ℝ))*budgetScale d m b) := mul_le_mul_of_nonneg_left visits (by positivity)
         _ = (6*d)*(((d:ℝ)+1)*(900*Real.log (g:ℝ))*budgetScale d m b) := by ring
         _ ≤ (6*d)*(43*((b:ℝ)+1+(d:ℝ)^(37*d))) := mul_le_mul_of_nonneg_left trans (by positivity)
         _ = _ := by ring
  have pre : (preprocessingProbes p:ℝ) ≤ 20000*(d:ℝ)^(187*d) := by exact_mod_cast preprocessing_dimension hd
  have eps : (d:ℝ)*(d:ℝ)^(37*d)≤(d:ℝ)^(187*d) := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1≤d by omega)) (by omega)
  have bd : (d:ℝ)≤(d:ℝ)*b := by
    calc _ = (d:ℝ)*1 := (mul_one _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hb) lower
  dsimp only
  change (preprocessingProbes p:ℝ)+((d:ℝ)+1)*coordinateVisits p (basePrime_prime d) s ≤ _
  linarith only [online,pre,eps,bd]

end EmptyBoxes
