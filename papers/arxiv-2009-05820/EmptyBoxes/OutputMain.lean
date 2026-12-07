import EmptyBoxes.RationalOutput
import EmptyBoxes.EffectivePrime

namespace EmptyBoxes
open Finset

def vectorTag {d : ℕ} (hd : 0<d) (k : ℕ) (v : Vector ℚ d) := ⌊(k:ℚ)*v[0]⌋₊

def expandVector {d : ℕ} (hd : 0<d) (k j : ℕ) (v : Vector ℚ d) : Vector ℚ d :=
  v.set 0 ((k:ℚ)*v[0]-j)

private theorem vectorTag_cast {d : ℕ} (hd : 0<d) (k : ℕ) (v : Vector ℚ d) :
    slabTag hd k (pointOfVector v)=vectorTag hd k v := by
  let t : ℚ := (k:ℚ)*v[0]
  have cast : (t:ℝ)=(k:ℝ)*((v[0]:ℚ):ℝ) := by simp [t]
  change ⌊(k:ℝ)*((v[0]:ℚ):ℝ)⌋₊=⌊t⌋₊
  rw [←cast]
  by_cases pos : 0≤t
  · apply (Nat.floor_eq_iff (by exact_mod_cast pos : 0≤(t:ℝ))).mpr
    exact ⟨by exact_mod_cast Nat.floor_le pos,by exact_mod_cast Nat.lt_floor_add_one t⟩
  · have tr : (t:ℝ)<0 := by exact_mod_cast lt_of_not_ge pos
    rw [Nat.floor_of_nonpos tr.le,Nat.floor_of_nonpos (lt_of_not_ge pos).le]

private theorem expandVector_cast {d : ℕ} (hd : 0<d) (k j : ℕ) (v : Vector ℚ d) :
    pointOfVector (expandVector hd k j v)=slabExpand hd k j (pointOfVector v) := by
  funext i
  by_cases zero : i.val=0
  · have eq : i=⟨0,hd⟩ := Fin.ext zero
    subst i; simp [pointOfVector,expandVector,slabExpand]
  · have ne : i≠⟨0,hd⟩ := fun eq => zero (congrArg Fin.val eq)
    simp [pointOfVector,expandVector,slabExpand,ne,Ne.symm zero]

private theorem filterSlab_cast {d : ℕ} (hd : 0<d) (b : ℕ) (vs : List (Vector ℚ d)) :
    (filterSlab (vectorTag hd) (expandVector hd) b vs).map pointOfVector =
      filterSlab (slabTag hd) (slabExpand hd) b (vs.map pointOfVector) := by
  unfold filterSlab
  generalize len : (vs.map pointOfVector).length=N
  rw [List.length_map] at len
  subst N
  simp only [List.map_map,Function.comp_def,vectorTag_cast]
  split <;> simp_all [List.filter_map,List.map_map,Function.comp_def,vectorTag_cast,expandVector_cast]

def inputScale (d b : ℕ) := (b+1)/(budgetFactor d*(2*(∏ i,basePrime d i)^11))+1

/-- The full deterministic output as exact rational vectors. -/
def outputVectors (d b : ℕ) (hd : 0<d) : List (Vector ℚ d) :=
  let bases := Vector.ofFn (basePrime d)
  let p (i : Fin d) := bases[i.val]
  let hp (i : Fin d) : (p i).Prime := by simpa [p,bases] using basePrime_prime d i
  filterSlab (vectorTag hd) (expandVector hd) b (preparedVectors p hp (inputScale d b))

open scoped Classical in
theorem deterministic_output {d : ℕ} (hd : 3≤d) (b : ℕ) :
    let out := outputVectors d b (by omega)
    out.length≤b ∧ (∀ v∈out,vectorInCube v) ∧
      dispersion (out.map pointOfVector).toFinset≤6000*d*(d+1)*Real.log d/((b:ℝ)+1) := by
  let p := basePrime d
  let γ := ∏ i,p i
  let m := 2*γ^11
  let q := budgetScale d m b
  let s := inputScale d b
  let vs := preparedVectors p (basePrime_prime d) s
  let out := outputVectors d b (by omega)
  let X := vs.map pointOfVector
  have eq : budget γ s=q := by dsimp [budget,q,budgetScale,m,s,inputScale,γ,p]; ring
  have hs : 0<s := Nat.succ_pos _
  have hγ : 16≤γ := by
    have a := prod_le_prod' (s:=univ) (fun (i : Fin d) _ => (show 3≤p i by have := basePrime_large hd i; dsimp [p]; omega))
    simp only [prod_const,card_univ,Fintype.card_fin] at a
    exact (show 16≤3^3 by decide).trans ((Nat.pow_le_pow_right (by decide) hd).trans a)
  have np : 0<budget γ s := by
    have h : 0<γ := by omega
    dsimp [budget]; positivity
  let P := (inputIndices p s).image (halton p (basePrime_prime d))
  have hits (G : GoodPair p (budget γ s)) : ∃ x∈P,G.Mem x := by
    obtain ⟨u,hu,h⟩ := inputIndices_hit p (basePrime_prime d) (basePrime_injective d) hγ hs G
    exact ⟨_,mem_image_of_mem _ hu,h⟩
  have geom := second_stage_explicit (by omega) np p (basePrime_prime d) (basePrime_large hd) P hits
  have represented : X.toFinset=rescaledPoints p P := preparedVectors_set _ _ _
  have unit : ∀ x∈X,inCube x := fun x hx => geom.2.1 x (represented ▸ List.mem_toFinset.mpr hx)
  have small : dispersion X.toFinset≤2/(q:ℝ) := by rw [represented,←eq]; exact geom.2.2
  have bound := preparedVectors_length p (basePrime_prime d) s hγ
  rw [show budget (∏ i,p i) s=q from eq] at bound
  have size : (X.length:ℝ)≤((d:ℝ)+1)*(900*Real.log (γ:ℝ))*q := by simpa [X,vs,γ] using bound
  obtain ⟨length,cube,disp⟩ := filterSlab_budget hd b X unit size small
  have bridge : out.map pointOfVector=filterSlab (slabTag (by omega)) (slabExpand (by omega)) b X := by
    simpa only [out,outputVectors,Vector.getElem_ofFn,p,s,vs,X] using filterSlab_cast (by omega) b vs
  rw [←bridge] at length cube disp
  exact ⟨by simpa [out] using length,fun v hv => (pointOfVector_cube v).mp (cube _ (List.mem_map_of_mem hv)),disp⟩

end EmptyBoxes
