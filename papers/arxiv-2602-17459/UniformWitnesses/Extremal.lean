import UniformWitnesses.Approximation
import UniformWitnesses.ThinFibers
import UniformWitnesses.RestrictedCount

namespace UniformWitnesses
open Finset
open scoped Classical
noncomputable section

namespace System
variable {V : Type*} [Fintype V] [DecidableEq V] {d s : ℕ} (M : System V d s)
local notation "n" => Fintype.card V

theorem outside_cover (x : V) :
    (M.F\star x d).card ≤ (M.F1.filter (x∉·)).card +
      ∑ B∈M.awayLarge x, ((M.members B).filter (x∉·)).card := by
  let big := (M.awayLarge x).biUnion fun B => (M.members B).filter (x∉·)
  have sub : M.F\star x d⊆(M.F1.filter (x∉·))∪big := by
    intro X h
    obtain ⟨f,nostar⟩ := mem_sdiff.mp h
    have out : x∉X := fun hx => nostar (mem_filter.mpr
      ⟨SmallVC.Polynomial.mem_layer.mpr (M.uniform _ f),hx⟩)
    rw [M.family_union] at f
    rcases mem_union.mp f with h1|h2
    · exact mem_union_left _ (mem_filter.mpr ⟨h1,out⟩)
    · obtain ⟨B,hB,hm⟩ := mem_biUnion.mp h2
      exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr
        ⟨hB,fun hx => out ((M.member_data hm).2 hx)⟩,mem_filter.mpr ⟨hm,out⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

/-- For the maximizing center, the off-star singleton fibers and the forbidden
sets compete for the missing star members. The remaining off-star fibers have
size at most a constant times the number of missing members divided by n. -/
theorem maximal_is_star {x : V} (hx : M.Modal x) (hs : 1≤s) (hd : 2*s≤d)
    (space : 2*(d+1)≤n) (top : (n-1).choose d≤M.F.card)
    (room : 2*starScale d*modelBound d+4*starScale d*exceptionScale d≤n)
    (pairRoom : 2*(4*starScale d)≤n)
    (thinRoom : 2*lossFactor (d+1-(s+1))*(d+1)≤n)
    (absorb : (2*(4*starScale d)*pairFactor d s+1)*thinFactor d s (s+1)<n) : M.F=star x d := by
  let L := (star x d\M.F).card
  let single := (M.F1.filter (x∉·)).card
  let U := (M.forbiddenAway x).card
  let big := ∑ B∈M.awayLarge x, ((M.members B).filter (x∉·)).card
  let K := 2*(4*starScale d)*pairFactor d s
  let C := thinFactor d s (s+1)
  have cap : single+U≤L := M.restricted_capacity x
  have miss : L≤(M.F\star x d).card := by
    have a := card_sdiff_add_card_inter (star x d) M.F
    have b := card_sdiff_add_card_inter M.F (star x d)
    rw [inter_comm] at a
    rw [← SmallVC.Polynomial.fullStar_card x d] at top
    change (star x d).card≤M.F.card at top
    dsimp only [L]
    omega
  have cover : (M.F\star x d).card≤single+big := M.outside_cover x
  have modal := M.modal_dominance hx hs hd space top room
  have pair := M.lemma2_14 x hs hd space pairRoom modal
  have singleCap : single ≤ K*U := by
    rw [show single=(((M.otherCenters x).biUnion M.members)\star x d).card by
      dsimp [single]; rw [M.outside_singletons]]
    exact (card_le_card sdiff_subset).trans ((M.singleton_union_count (filter_subset ..) (by omega)).trans pair)
  have small : big*n≤C*L := M.claim2_12_outside x (by omega) space thinRoom
  have ubig : U≤big := by omega
  have total : L≤(K+1)*big :=
    (miss.trans cover).trans ((Nat.add_le_add_right (singleCap.trans (Nat.mul_le_mul_left K ubig)) big).trans_eq
      (by ring))
  have vanish : L=0 := by
    by_contra! nz
    have h : n*L≤((K+1)*C)*L := calc
      n*L ≤ n*((K+1)*big) := Nat.mul_le_mul_left _ total
      _ = (K+1)*(big*n) := by ring
      _ ≤ (K+1)*(C*L) := Nat.mul_le_mul_left _ small
      _ = _ := by ring
    have hl : 0<L := Nat.pos_of_ne_zero nz
    exact (Nat.mul_lt_mul_of_pos_right absorb hl).not_ge h
  have noBig : big=0 := by
    have hn : 0<n := by omega
    rw [vanish,Nat.mul_zero] at small
    exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp small)).resolve_right hn.ne'
  have noOutside : (M.F\star x d).card=0 := by omega
  exact subset_antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp noOutside))
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp vanish))

end System

/-- Theorem 1.4, including the equality characterization. The threshold depends
only on d and s and applies to every witness family on every larger ground set. -/
theorem theorem1_4 (d s : ℕ) (hs : 1≤s) (hd : 2*s≤d) :
    ∃ N : ℕ, ∀ n≥N, ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) → UniformWitness F s →
      F.card≤(n-1).choose d ∧ (F.card=(n-1).choose d → ∃ x, F=star x d) := by
  let threshold := 2*(d+1)+(2*starScale d*modelBound d+4*starScale d*exceptionScale d)+
    2*(4*starScale d)+2*lossFactor (d+1-(s+1))*(d+1)+
    ((2*(4*starScale d)*System.pairFactor d s+1)*System.thinFactor d s (s+1)+1)
  refine ⟨threshold,?_⟩
  intro n hn F un wit
  dsimp only [threshold] at hn
  by_cases top : (n-1).choose d≤F.card
  · letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    obtain ⟨M,eq⟩ := system_exists un wit
    obtain ⟨x,hx⟩ := M.exists_modal (by simp; omega)
    have h := M.maximal_is_star hx hs hd (by simp only [Fintype.card_fin]; omega)
      (by simpa only [Fintype.card_fin,eq] using top) (by simp only [Fintype.card_fin]; omega)
      (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega)
      (by simp only [Fintype.card_fin]; omega)
    rw [eq] at h
    have size := congrArg card h
    rw [SmallVC.Polynomial.fullStar_card,Fintype.card_fin] at size
    exact ⟨size.le,fun _ => ⟨x,h⟩⟩
  · exact ⟨(Nat.lt_of_not_ge top).le,fun e => (top e.ge).elim⟩

end
end UniformWitnesses
