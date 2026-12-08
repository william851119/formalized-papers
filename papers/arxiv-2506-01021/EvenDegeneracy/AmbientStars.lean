import EvenDegeneracy.PrincipalStars
import EvenDegeneracy.Stars.PairedCoordinates

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def sideVertices (B S : Finset V) : Finset B := univ.filter fun v=>v.val∈S

theorem internal_eq_within (B : Finset V) : Stars.internal B=potentialWithin B := by
  ext ⟨e,ne⟩
  induction e using Sym2.inductionOn with
  | _ v w =>
    have off : v≠w := by simpa using ne
    change Stars.edgeOf v w off∈Stars.internal B ↔ Stars.edgeOf v w off∈potentialWithin B
    rw [Stars.edgeOf_internal,potentialWithin,pair_between_iff _ (show (Stars.edgeOf v w off).val=s(v,w) from rfl)]
    tauto

theorem star_inside (v : V) {B : Finset V} (hv : v∈B) (S : Finset V) :
    star v S ∩ Stars.internal B = star v (S∩B) := by
  ext e
  rw [internal_eq_within,potentialWithin,mem_inter,mem_star,mem_star]
  constructor
  · rintro ⟨⟨w,hw,eq⟩,inside⟩
    exact ⟨w,mem_inter.mpr ⟨hw,by simpa [hv] using (pair_between_iff e eq B B).mp inside⟩,eq⟩
  · rintro ⟨w,hw,eq⟩
    exact ⟨⟨w,(mem_inter.mp hw).1,eq⟩,(pair_between_iff e eq B B).mpr (Or.inl ⟨hv,(mem_inter.mp hw).2⟩)⟩

theorem parity_local (B S : Finset V) (v : B) (x : Pair V→Bit) :
    Stars.parity (Stars.sideBits B x) (Stars.star v (sideVertices B S)) =
      Stars.parity x (star v.val (S∩B)) := by
  rw [Stars.parity_star_degree,←Stars.star_eq_random,Stars.parity_star_degree]
  have eq : decode (Stars.sideBits B x)=(decode x).induce (B:Set V) := Stars.decodeInside_eq B x
  rw [eq]
  apply congrArg (Nat.cast : ℕ→Bit)
  unfold neighborCount
  apply Finset.card_bij (fun z _=>z.val)
  · intro z hz
    obtain ⟨hv,adj⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hv).2,z.property⟩,adj⟩
  · exact fun _ _ _ _ h=>Subtype.ext h
  · intro z hz
    obtain ⟨hw,adj⟩ := mem_filter.mp hz
    exact ⟨⟨z,(mem_inter.mp hw).2⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hw).1⟩,adj⟩,rfl⟩

/-- If all exterior edge indicators have been fixed, a full parity query centered in B
has exactly the information in its internal query on the B-side edge coordinates. -/
theorem parity_side_iff {B C : Finset V} (disj : Disjoint B C) (v : B) (S : Finset V)
    (x y : Pair V→Bit) (raw : outside (Stars.interior B C) x=outside (Stars.interior B C) y) :
    Stars.parity x (star v.val S)=Stars.parity y (star v.val S) ↔
    Stars.parity (Stars.sideBits B x) (Stars.star v (sideVertices B S)) =
      Stars.parity (Stars.sideBits B y) (Stars.star v (sideVertices B S)) := by
  rw [parity_local,parity_local,←star_inside v.val v.property S]
  let E := star v.val S
  have same : Stars.parity x (E\Stars.internal B)=Stars.parity y (E\Stars.internal B) := by
    apply sum_congr rfl
    intro e he
    obtain ⟨inE,off⟩ := mem_sdiff.mp he
    have nc : e∉Stars.internal C := by
      rw [internal_eq_within]
      exact disjoint_left.mp (star_internal_disjoint (T:=S) (disjoint_left.mp disj v.property)) inE
    exact congrFun raw ⟨e,fun h=>(mem_union.mp h).elim off nc⟩
  rw [Stars.parity_restrict x E (Stars.internal B),Stars.parity_restrict y E (Stars.internal B),same]
  exact add_left_inj _

end
end EvenDegeneracy.UW
