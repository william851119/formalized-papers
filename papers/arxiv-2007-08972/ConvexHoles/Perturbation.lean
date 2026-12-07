import ConvexHoles.GeneralPosition
import ConvexHoles.InteriorStability

namespace ConvexHoles
open Set Metric Filter
open scoped Classical Topology
noncomputable section
variable {d : ℕ}

def PreservesInterior {I : Type*} (p g : I → Space d) : Prop :=
  ∀ S : Finset I, ∀ i, p i∈convInterior (p '' (S : Set I)) → g i∈convInterior (g '' (S : Set I))

/-- All strict convex-hull incidences of a finite labeled configuration
persist under a sufficiently small simultaneous perturbation. -/
theorem eventually_preservesInterior {I : Type*} [Fintype I] (p : I → Space d) :
    ∀ᶠ g : I → Space d in 𝓝 p, PreservesInterior p g := by
  classical
  change ∀ᶠ g in 𝓝 p, ∀ S : Finset I, ∀ i, _
  simp only [Filter.eventually_all]
  intro S i inside
  have image (f : I → Space d) : range (fun j : ↥S => f j.val)=f '' (S : Set I) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,hj⟩,rfl⟩
  have start : p i∈convInterior (range (fun j : ↥S => p j.val)) := by rwa [image]
  have h := hull_interior_eventually (fun j : ↥S => p j.val) (fun (g : I → Space d) j => g j.val)
    (p i) (fun g => g i) start (fun j => (continuous_apply j.val).tendsto _) ((continuous_apply i).tendsto _)
  filter_upwards [h] with g preserved
  rwa [←image g]

private theorem transfer_holeFree (V : Finset (Space d)) (g : ↥V ↪ Space d)
    (preserves : PreservesInterior (fun z : ↥V => z.val) g) {l : ℕ} (hf : HoleFree V l) :
    HoleFree (Finset.univ.map g) l := by
  intro U sub size
  let S := Finset.univ.filter (fun z : ↥V => g z∈U)
  have image : S.map g=U := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hz).2
    · intro hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp (sub hx)
      exact Finset.mem_map.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  let T := S.map (Function.Embedding.subtype (·∈V))
  have TV : T⊆V := by intro x hx; obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hx; exact z.property
  have sizeT : T.card=l := by
    calc
      T.card = S.card := Finset.card_map ..
      _ = U.card := by rw [←image,Finset.card_map]
      _ = _ := size
  obtain ⟨x,xV,xinterior⟩ := hf T TV sizeT
  let i : ↥V := ⟨x,xV⟩
  have coeU : (U : Set (Space d))=g '' (S : Set ↥V) := by rw [←image,Finset.coe_map]
  have coeT : (T : Set (Space d))=(fun z : ↥V => z.val) '' (S : Set ↥V) := Finset.coe_map ..
  rw [coeT] at xinterior
  exact ⟨g i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,coeU ▸ preserves S i xinterior⟩

/-- Perturb the entire point set into general position, preserving its
cardinality and every hole-free order simultaneously. -/
theorem general_position_perturb (V : Finset (Space d)) (hd : 0<d) {r : ℝ} (hr : 0<r) :
    ∃ g : ↥V ↪ Space d, (∀ i, dist (g i) i.val<r) ∧ GeneralPosition (Finset.univ.map g) ∧
      (Finset.univ.map g).card=V.card ∧ ∀ l, HoleFree V l → HoleFree (Finset.univ.map g) l := by
  let p (i : ↥V) := i.val
  obtain ⟨s,sp,within⟩ := Metric.mem_nhds_iff.mp (eventually_preservesInterior p)
  obtain ⟨g,gp,near⟩ := general_position_approximation hd p (lt_min hr sp)
  have pers : PreservesInterior p g := within ((dist_pi_lt_iff sp).mpr fun i => (near i).trans_le (min_le_right ..))
  exact ⟨g,(fun i => (near i).trans_le (min_le_left ..)),gp,by simp,fun _ hf => transfer_holeFree V g pers hf⟩

theorem HoleFree.no_hole {V A : Finset (Space d)} {l : ℕ} (hf : HoleFree V l)
    (size : A.card=l) : ¬IsHole V A := by
  rintro ⟨sub,_,empty⟩
  obtain ⟨x,xV,xin⟩ := hf A sub size
  exact Set.disjoint_left.mp empty xV xin

end
end ConvexHoles
