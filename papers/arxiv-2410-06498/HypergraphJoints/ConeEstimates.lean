import HypergraphJoints.ConeMaximum
import HypergraphJoints.ConeLower
import HypergraphJoints.ConeUpper
import HypergraphJoints.CoverDuality

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {H : Finset (Finset (Fin d))}

theorem upper_of_simpleBound (simple : SimpleBound) (noiso : NoIsolates H) (hd : 0<d) :
    ∃C:ℝ, 0<C ∧ ∀t n : ℕ, (maximum H t n:ℝ)≤C*(n:ℝ)^(rho H) := by
  obtain ⟨⟨w,cover,opt⟩,_⟩:=optimal_weights H noiso
  obtain ⟨C,hC,upper⟩:=upper_of_cover simple noiso hd cover
  refine ⟨C,hC,?_⟩
  intro t n
  obtain ⟨V,inst,G,size,count⟩:=(maximum_spec noiso hd t n).1
  letI := inst
  simpa only [size,count,opt] using upper t V G

/-- The lower half of Theorem 1.2. The maximum is taken over hosts with
exactly n edges and the lower coefficient is strictly positive. -/
theorem friedgut_kahn_lower (noiso : NoIsolates H) (hd : 0<d) :
    ∃c:ℝ, 0<c ∧ ∀n≥H.card, c*(n:ℝ)^(rho H)≤(maximum H 0 n:ℝ) := by
  obtain ⟨_,⟨x,dual,opt⟩⟩:=optimal_weights H noiso
  obtain ⟨e,he,_⟩:=noiso ⟨0,hd⟩
  obtain ⟨c,hc,lower⟩:=lower_of_dual dual ⟨e,he⟩
  refine ⟨c,hc,?_⟩
  intro n hn
  obtain ⟨V,inst,G,size,count⟩:=lower n hn
  letI := inst
  rw [←opt]
  exact count.trans (Nat.cast_le.mpr ((maximum_spec noiso hd 0 n).2 ⟨V,inst,G,size,rfl⟩))

end
end HypergraphJoints.Cone
