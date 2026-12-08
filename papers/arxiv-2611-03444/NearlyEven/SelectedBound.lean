import NearlyEven.ScanCheckpoints
import EvenDegeneracy.Random.Observation

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Every bit touching the random part has both outcomes of probability ≥q. -/
structure RandomPart (θ : Coord V→ℝ) (A : Finset V) (q : ℝ) : Prop where
  edges : ∀x y,y∈A→x≠y→q≤θ (edgeCoord x y) ∧ θ (edgeCoord x y)≤1-q
  labels : ∀x∈A,q≤θ (.inr x) ∧ θ (.inr x)≤1-q

theorem mass_le {q h : ℝ} (hθ : q≤h ∧ h≤1-q) (b : Bit) : bitMass h b≤1-q := by
  rcases bit_cases b with s|s <;> simp [s,bitMass] <;> linarith [hθ.1,hθ.2]

omit [Fintype V] in
theorem mass_bundle {θ : Coord V→ℝ} {A X Y : Finset V} {q : ℝ}
    (rates : RandomPart θ A q) (dis : Disjoint X Y) (inA : Y⊆A) :
    ∀i∈bundle X Y,∀b,bitMass (θ i) b≤1-q := by
  intro i m b
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_bundle.mp m
  exact mass_le (rates.edges x y (inA hy) (fun e=>disjoint_left.mp dis hx (e ▸ hy))) b

theorem sum_cells {Y K : Type*} [Fintype Y] [Fintype K] (D : Law Y) (key : Y→K) (bad : Y→Prop)
    (c : ℝ) (each : ∀L,prob D (fun u=>key u=L ∧ bad u)≤c*prob D (fun u=>key u=L)) :
    prob D bad≤c := by
  have total : (∑L,prob D (fun u=>key u=L))=1 := by
    have e := prob_sum_fibers D key (fun _=>True); simpa [prob_true] using e.symm
  rw [prob_sum_fibers D key bad,←mul_one c,←total,mul_sum]
  exact sum_le_sum (fun L _=>each L)

theorem empty_bound {Y : Type*} [Fintype Y] (D : Law Y) (bad : Y→Prop) (off : ¬∃u,bad u)
    {z : ℝ} (nonneg : 0≤z) : prob D bad≤z := by
  have no (u : Y) := not_exists.mp off u
  simpa [prob,no] using nonneg

theorem claim2_7 (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1)
    (S A X Y : Finset V) {q : ℝ} (hq : q≤1) (rates : RandomPart θ A q)
    (inA : Y⊆A) (ys : Y⊆S) (order : ∀x∈X,∀y∈Y,x<y) :
    prob (bitPi θ lo hi) (fun u=>X⊆remaining S (tapeLabels u) ∧ Disjoint Y (remaining S (tapeLabels u)))≤
    (1-q)^(X.card*Y.card) := by
  let D := bitPi θ lo hi
  let bad (u : Tape V) := X⊆remaining S (tapeLabels u) ∧ Disjoint Y (remaining S (tapeLabels u))
  let key (u : Tape V) := transcript (S\X) (tapeLabels u) S.card
  let c := 1-q
  have dis : Disjoint X Y := disjoint_left.mpr (fun _ hx hy=>lt_irrefl _ (order _ hx _ hy))
  apply sum_cells D key bad
  intro L
  let hit (u : Tape V) := key u=L ∧ bad u
  let prior (u : Tape V) := key u=L
  change prob D hit≤c^_ * prob D prior
  by_cases ex : ∃u,hit u
  case neg => exact empty_bound D hit ex (mul_nonneg (pow_nonneg (sub_nonneg.mpr hq) _) (prob_nonneg ..))
  have data {u : Tape V} (h : hit u) : Y⊆past L S.card ∧ Disjoint X (past L S.card) ∧ Checked L X Y u := by
    let F := transcript S (tapeLabels u) S.card
    have src : Prefix S (tapeLabels u) F := (prefix_iff ..).mpr rfl
    have st := prefix_state src (le_refl S.card)
    obtain ⟨keyL,inside,omitY⟩ := h
    change X⊆S\state S (tapeLabels u) S.card at inside
    rw [st] at inside
    have off : Disjoint X (past F S.card) := disjoint_left.mpr (fun x hx=>(mem_sdiff.mp (inside hx)).2)
    have agree := (prefix_iff F).mp (prefix_shrink src off)
    have id : F=L := agree.symm.trans keyL
    rw [←id]
    have stop : choice S (tapeLabels u) (past F S.card)=none := by
      rw [←st];exact reach_stop S (tapeLabels u) S.card le_rfl
    refine ⟨fun y hy=>?_,off,checks_of_run src stop inside order⟩
    by_contra missing
    exact disjoint_left.mp omitY hy (mem_sdiff.mpr ⟨ys hy,st ▸ missing⟩)
  obtain ⟨u,hu⟩ := ex
  obtain ⟨sub,off,_⟩ := data hu
  rw [←bundle_card dis]
  apply fiber_bound θ lo hi (bundle X Y) (mass_bundle rates dis inA) prior hit (fun _ h=>h.1)
  · intro u v agree h
    have cut : Disjoint X (S\X) := disjoint_left.mpr (fun x hx hm=>(mem_sdiff.mp hm).2 hx)
    exact (prefix_iff L).mp (prefix_off dis cut agree ((prefix_iff L).mpr h))
  · exact fun u v agree a b=>checkpoints_unique sub off agree (data a).2.2 (data b).2.2

end
end NearlyEven.Scan
