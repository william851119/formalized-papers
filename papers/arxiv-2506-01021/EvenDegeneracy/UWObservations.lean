import EvenDegeneracy.UWRestrict

namespace EvenDegeneracy.UW.Grid
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s N Q : ℕ} (D : Grid V s N Q)

def sigma₁ (live : Finset V) := (univ : Finset (Pair V)) \ (potentialWithin live ∪ D.sigma)

theorem obs4_6_edges (live earlier : Finset V) {a : V} (out : a∉D.W)
    (gone : Disjoint earlier live) (reserveOff : Disjoint earlier D.reserve) :
    star a earlier ⊆ D.sigma₁ live := by
  intro e he
  obtain ⟨w,hw,eq⟩ := (mem_star ..).mp he
  have off : a∉D.reserve := fun h=>out (D.reserve_sub h)
  have dead := disjoint_left.mp gone hw
  have nres := disjoint_left.mp reserveOff hw
  simp [sigma₁,potentialWithin,pair_between_iff e eq,D.pair_sigma e eq,out,off,dead,nres]

/-- Observation 4.6. The full degree parity at a previously revealed vertex and the
individual edges in Σ₁ determine its queried degree parity. -/
theorem observation4_6 (live earlier : Finset V) {a : V} (out : a∉D.W)
    (gone : Disjoint earlier live) (reserveOff : Disjoint earlier D.reserve)
    (G H : SimpleGraph V) (par : edgeParity G (star a univ)=edgeParity H (star a univ))
    (agree : ∀e∈D.sigma₁ live,encode G e=encode H e) :
    edgeParity G (star a (univ\earlier))=edgeParity H (star a (univ\earlier)) := by
  have heq : edgeParity G (star a earlier)=edgeParity H (star a earlier) :=
    sum_congr rfl (fun e he=>agree e (D.obs4_6_edges live earlier out gone reserveOff he))
  have sub : star a earlier⊆star a (univ : Finset V) := star_mono (subset_univ _)
  have split (K : SimpleGraph V) :
      edgeParity K (star a (univ\earlier)) + edgeParity K (star a earlier)=edgeParity K (star a univ) := by
    rw [←star_sdiff]; exact sum_sdiff sub
  exact add_right_cancel ((split G).trans (par.trans (by simpa [heq] using (split H).symm)))

theorem obs4_7_edges (live tested : Finset V) {u : V} (out : u∉D.W) (gone : u∉live)
    (reserveOff : Disjoint tested D.reserve) : star u tested ⊆ D.sigma₁ live := by
  intro e he
  obtain ⟨w,hw,eq⟩ := (mem_star ..).mp he
  have off : u∉D.reserve := fun h=>out (D.reserve_sub h)
  have nres := disjoint_left.mp reserveOff hw
  simp [sigma₁,potentialWithin,pair_between_iff e eq,D.pair_sigma e eq,out,off,gone,nres]

/-- Observation 4.7. Every previously exposed pivot-to-block edge is read from Σ₁. -/
theorem observation4_7 (live tested : Finset V) {u : V} (out : u∉D.W) (gone : u∉live)
    (reserveOff : Disjoint tested D.reserve) (G H : SimpleGraph V)
    (agree : ∀e∈D.sigma₁ live,encode G e=encode H e) :
    ∀e∈star u tested,encode G e=encode H e :=
  fun e he=>agree e (D.obs4_7_edges live tested out gone reserveOff he)

end
end EvenDegeneracy.UW.Grid
