import NearlyEven.SelectedBound

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def endChecks {k : ℕ} (L : Fin k→Option V) (Z : Finset V) (u : Tape V) :=
  ∀z∈Z,tapeLabels u (past L k) z=1

theorem terminal_cost (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1)
    {q : ℝ} (hq : q≤1) {A S Z : Finset V} (rates : RandomPart θ A q) (inA : Z⊆A)
    {k : ℕ} (L : Fin k→Option V) (live : ∀i,∃a,L i=some a) (off : Disjoint Z (past L k)) :
    prob (bitPi θ lo hi) (fun u=>Prefix S (tapeLabels u) L ∧ endChecks L Z u)≤
      (1-q)^Z.card*prob (bitPi θ lo hi) (fun u=>Prefix S (tapeLabels u) L) := by
  let D := bitPi θ lo hi
  let prior (u : Tape V) := Prefix S (tapeLabels u) L
  let hit (u : Tape V) := prior u ∧ endChecks L Z u
  by_cases ex : ∃u,prior u
  case neg=>
    exact empty_bound D hit (fun ⟨u,hu⟩=>ex ⟨u,hu.1⟩) (mul_nonneg (pow_nonneg (sub_nonneg.mpr hq) _) (prob_nonneg ..))
  obtain ⟨u₀,realized⟩ := ex
  cases k with
  | zero=>
    let T := Z.image (Sum.inr : V→Coord V)
    have card : T.card=Z.card := card_image_of_injective _ Sum.inr_injective
    rw [←card]
    have mass : ∀i∈T,∀b,bitMass (θ i) b≤1-q := by
      intro i mi b; obtain ⟨z,hz,rfl⟩ := mem_image.mp mi
      exact mass_le (rates.labels z (inA hz)) b
    apply fiber_bound θ lo hi T mass _ _ (fun _ h=>h.1)
    · intro u v agree h i; exact Fin.elim0 i
    · intro u v agree hu hv
      funext i
      by_cases m : i∈T
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp m
        simpa [tapeLabels] using (hu.2 z hz).trans (hv.2 z hz).symm
      · exact agree i m
  | succ k=>
    let j := Fin.last k
    obtain ⟨w,sel⟩ := live j
    have wm : w∈past L (k+1) := mem_past.mpr ⟨j,j.isLt,sel⟩
    have wz : w∉Z := fun h=>disjoint_left.mp off h wm
    have dis : Disjoint ({w}:Finset V) Z := by simpa using wz
    have card : (bundle {w} Z).card=Z.card := by simp [bundle_card dis]
    rw [←card]
    apply fiber_bound θ lo hi (bundle {w} Z) (mass_bundle rates dis inA) _ _ (fun _ h=>h.1)
    · intro u v agree h i
      rw [←h i]
      apply choice_congr
      intro z hz
      apply tape_congr dis (fun d md=>(agree d md).symm)
      intro b hb
      have bZ : b∉Z := fun h=>disjoint_left.mp off h (past_mono L i.isLt.le hb)
      have bw : b≠w := by
        rintro rfl
        obtain ⟨a,ai,ea⟩ := mem_past.mp hb
        have tie := prefix_injective realized ea sel
        have too : a.val=k := congrArg Fin.val tie
        omega
      simp [bZ,bw]
    · intro u v agree hu hv
      funext i
      by_cases m : i∈bundle {w} Z
      · obtain ⟨x,hx,z,hz,rfl⟩ := mem_bundle.mp m
        have xw := mem_singleton.mp hx; subst x
        have all : ∀b∈(past L (k+1)).erase w,tapeEdge u z b=tapeEdge v z b := by
          intro b hb
          have bw := (mem_erase.mp hb).1
          have zw : z≠w := fun e=>wz (e ▸ hz)
          exact edge_agree dis agree (by simp [bw,zw])
        have eq := (hu.2 z hz).trans (hv.2 z hz).symm
        unfold tapeLabels at eq
        rw [label_agree dis agree z] at eq
        have eq := add_left_cancel eq
        rw [←add_sum_erase _ _ wm,←add_sum_erase _ (tapeEdge v z) wm,sum_congr rfl all] at eq
        have zw : z≠w := fun e=>wz (e ▸ hz)
        simpa [tapeEdge,zw,edgeCoord_comm z w] using add_right_cancel eq
      · exact agree i m

end
end NearlyEven.Scan
