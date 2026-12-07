import ConvexHoles.PentagonIslands
import ConvexHoles.SignatureTriangles

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A certificate using only orientations: the vertices form a strictly
counterclockwise cycle, and every nonvertex is excluded by a supporting
edge. Indices in Fin 5 are cyclic. -/
def FiveCycleCertificate {ι : Type*} (sign : ι→ι→ι→Bool) (v : Fin 5 ↪ ι) : Prop :=
  (∀ i j : Fin 5,j≠i → j≠i+1 → sign (v i) (v (i+1)) (v j)=true) ∧
  ∀ x : ι,(∀i,x≠v i) → ∃ i : Fin 5,sign (v i) (v (i+1)) x=false

private theorem cyclic_ne (i : Fin 5) : i≠i+1 ∧ i-1≠i+1 ∧ i-1+1=i := by
  fin_cases i <;> decide

/-- A sign-only empty-pentagon certificate gives a genuine five-hole of the
original point set. In particular absence of a geometric hole rules out
each such cycle in a Boolean encoding. -/
theorem certified_five_hole (V : Finset (Space 2)) (gp : GeneralPosition V) (v : Fin 5 ↪ ↥V)
    (cert : FiveCycleCertificate (fun a b c => tripleSign a.val b.val c.val) v) :
    Finset.univ.image (fun i => (v i).val)∈holes V 5 := by
  let P (i : Fin 5) := (v i).val
  let A := Finset.univ.image P
  have inj : Function.Injective P := fun _ _ eq => v.injective (Subtype.ext eq)
  have sub : A⊆V := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (v i).property
  have sign (i j : Fin 5) (a : j≠i) (b : j≠i+1) : 0<planarOrientation (P i) (P (i+1)) (P j) := by
    simpa [tripleSign,P] using cert.1 i j a b
  have positive (i j : Fin 5) : 0≤planarOrientation (P i) (P (i+1)) (P j) := by
    by_cases a : j=i
    · simp [a]
    by_cases b : j=i+1
    · simp [b]
    exact (sign i j a b).le
  have convex : ConvexPosition A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    let h := orientationHeight (P (i-1)) (P i) + orientationHeight (P i) (P (i+1))
    have atI : h (P i)=0 := by simp [h]
    have strict {j : Fin 5} (ji : j≠i) : 0<h (P j) := by
      change 0<orientationHeight _ _ _+orientationHeight _ _ _
      simp only [orientationHeight_apply]
      have prev := cyclic_ne i
      have left := positive (i-1) j
      rw [prev.2.2] at left
      by_cases n : j=i+1
      · apply add_pos_of_pos_of_nonneg _ (positive i j)
        have t := sign (i-1) j (by rw [n]; exact prev.2.1.symm) (by rw [prev.2.2]; exact ji)
        rwa [prev.2.2] at t
      · exact add_pos_of_nonneg_of_pos left (sign i j ji n)
    apply (extreme_iff_not_in_erase (show P i∈A from mem_image_of_mem _ (mem_univ _))).mpr
    intro lies
    have inside : (A.erase (P i) : Set _)⊆h ⁻¹' Set.Ioi 0 := by
      intro z hz
      change z∈A.erase (P i) at hz
      obtain ⟨diff,mem⟩ := mem_erase.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp mem
      exact strict (fun e => diff (congrArg P e))
    have false_ : 0<h (P i) := convexHull_min inside (Convex.affine_preimage _ (convex_Ioi _)) lies
    linarith
  change A∈holes V 5
  refine mem_holes.mpr ⟨by simp [A,card_image_of_injective _ inj],sub,convex,Set.disjoint_left.mpr ?_⟩
  intro x hx inside
  by_cases mem : x∈A
  · exact extreme_outside_interior (convex x mem) inside
  let z : ↥V := ⟨x,hx⟩
  have diff (i : Fin 5) : z≠v i := by
    intro e
    have eq : x=P i := congrArg Subtype.val e
    exact mem (eq ▸ mem_image_of_mem P (mem_univ i))
  obtain ⟨i,neg⟩ := cert.2 z diff
  have weak : ¬0<planarOrientation (P i) (P (i+1)) x := by simpa [tripleSign,P,z] using neg
  have nz := orientation_nonzero gp (v i).property (v (i+1)).property hx
    (inj.ne (cyclic_ne i).1) (fun e => diff i (Subtype.ext e.symm)) (fun e => diff (i+1) (Subtype.ext e.symm))
  have pos := hull_on_left (a:=P i) (b:=P (i+1)) (S:=(A:Set _)) (by
    intro p hp
    change p∈univ.image P at hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact positive i j) (interior_subset inside)
  exact nz (le_antisymm (le_of_not_gt weak) pos)

end
end ConvexHoles
