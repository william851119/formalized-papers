import ConvexHoles.PlanarConjecture
import ConvexHoles.HoleCount

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

def tripleSign (a b c : Space 2) := decide (0<planarOrientation a b c)

/-- Entries are in lexicographic order on the four increasing triples.
Every triple of selected entries with agreeing ends has the same middle
entry. Equivalently, the packet changes sign at most once. -/
def PacketAllowed (a b c d : Bool) : Prop :=
  (a=c → b=a) ∧ (a=d → b=a ∧ c=a) ∧ (b=d → c=b)

theorem eight_packet_patterns : ∀ a b c d : Bool,PacketAllowed a b c d ↔
    [a,b,c,d]∈[[false,false,false,false],[false,false,false,true],[false,false,true,true],
     [false,true,true,true],[true,true,true,true],[true,true,true,false],[true,true,false,false],
     [true,false,false,false]] := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [PacketAllowed]

private theorem weighted_middle {u v w x y z : ℝ} (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (eq : u*y=v*x+w*z) (same : decide (0<x)=decide (0<z)) :
    decide (0<y)=decide (0<x) := by
  simp only [decide_eq_decide] at same ⊢
  by_cases h : 0<x
  · have yz := add_pos (mul_pos hv h) (mul_pos hw (same.mp h))
    rw [←eq] at yz
    exact iff_of_true ((mul_pos_iff_of_pos_left hu).mp yz) h
  · have xz := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hv.le (le_of_not_gt h))
      (mul_nonpos_of_nonneg_of_nonpos hw.le (le_of_not_gt (h ∘ same.mpr)))
    rw [←eq] at xz
    exact iff_of_false (fun pos => (mul_pos hu pos).not_ge xz) h

/-- Soundness of the eight four-point clauses for an x-sorted realization.
The formulas are interpolation identities for signed triangle areas. -/
theorem signature_packet {a b c d : Space 2} (ab : a 0<b 0) (bc : b 0<c 0) (cd : c 0<d 0) :
    PacketAllowed (tripleSign a b c) (tripleSign a b d) (tripleSign a c d) (tripleSign b c d) := by
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  refine ⟨weighted_middle (sub_pos.mpr ac) (sub_pos.mpr ad) (sub_pos.mpr ab) ?_,
    fun same => ⟨weighted_middle (sub_pos.mpr bc) (sub_pos.mpr bd) (sub_pos.mpr ab) ?_ same,
      weighted_middle (sub_pos.mpr bc) (sub_pos.mpr cd) (sub_pos.mpr ac) ?_ same⟩,
    weighted_middle (sub_pos.mpr bd) (sub_pos.mpr cd) (sub_pos.mpr ad) ?_⟩ <;>
    dsimp only [planarOrientation] <;> ring

theorem orientation_cyclic (a b c : Space 2) : planarOrientation a b c=planarOrientation b c a := by
  unfold planarOrientation
  ring

theorem orientation_swap (a b c : Space 2) : planarOrientation a c b= -planarOrientation a b c := by
  unfold planarOrientation
  ring

/-- Distinct triples in general position receive an honest sign, including
when no choice of x-coordinate has yet been made. -/
theorem orientation_nonzero {V : Finset (Space 2)} (gp : GeneralPosition V) {a b c : Space 2}
    (av : a∈V) (bv : b∈V) (cv : c∈V) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    planarOrientation a b c≠0 := by
  intro vanish
  let L : Space 2 →ₗ[ℝ] ℝ := (b 0-a 0) • (EuclideanSpace.proj 1).toLinearMap -
    (b 1-a 1) • (EuclideanSpace.proj 0).toLinearMap
  have nz : L≠0 := by
    intro zero
    have x := LinearMap.congr_fun zero (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have y := LinearMap.congr_fun zero (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simp [L,EuclideanSpace.proj] at x y
    apply ab
    ext i
    fin_cases i
    · change a 0=b 0
      linarith
    · change a 1=b 1
      linarith
  let W := AffineSubspace.mk' a L.ker
  have rk : Module.finrank ℝ W.direction<2 := by
    rw [AffineSubspace.direction_mk']
    simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (fun top => nz (LinearMap.ker_eq_top.mp top)))
  have bw : b∈W := by
    apply AffineSubspace.mem_mk'.mpr
    change (b 0-a 0)*(b 1-a 1) - (b 1-a 1)*(b 0-a 0) = 0
    ring
  have cw : c∈W := AffineSubspace.mem_mk'.mpr (show L (c-a)=0 from vanish)
  have sub : ({a,b,c} : Finset _) ⊆ V.filter (·∈W) :=
    Finset.insert_subset (mem_filter.mpr ⟨av,AffineSubspace.self_mem_mk' ..⟩)
      (Finset.insert_subset (mem_filter.mpr ⟨bv,bw⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨cv,cw⟩)))
  have lim := (Finset.card_le_card sub).trans (gp W rk)
  simp [ab,ac,bc] at lim
  omega

end
end ConvexHoles
