import BrownErdosSos.ConflictBounds
import BrownErdosSos.AlterationParameters
import BrownErdosSos.SurvivingSeed

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {r t a b : ℕ}

/-- The two inequalities in (6), with the number of conflicts counted
before deletion and with every auxiliary edge included in Z. -/
def Realizes (S : Seed V r t) (a b N : ℕ) (c Λ : ℝ) (ω : Finset (Atom (dangerous S b) N)) : Prop :=
  let X := (selected _ ω).card
  let Y := (conflicts S a b (selected _ ω)).card
  c*(N:ℝ)^t/2≤(X:ℝ)-Y ∧
    (ω.toRight.card:ℝ)≤(4*(dangerous S b).card/Λ)*((X:ℝ)-Y)

theorem realization_from_savings (S : Seed V r t) (ht : 0<t) (tr : t<r)
    (danger : (dangerous S b).Nonempty) {Λ : ℝ} (Λpos : 0<Λ)
    (classify : ∀N q,2≤q → q≤a → ∀(F : Fin q→Transversal V N) code,
      Recorded S a b F code → Saving (dangerous S b) t F) :
    ∃δ : ℝ,0<δ ∧ δ≤1 ∧ Λ*δ≤1 ∧ ∃M : ℕ,0<M ∧ ∀N≥M,∃ω,Realizes S a b N (Λ*δ) Λ ω := by
  classical
  let B := dangerous S b
  let K := hardCoefficient B a Λ
  obtain ⟨δ,dpos,d1,c1,hard⟩ := choose_delta (hardCoefficient_nonneg B a Λpos.le) Λpos
  let c := Λ*δ
  have cpos : 0<c := mul_pos Λpos dpos
  let C := easyCoefficient B a Λ δ
  obtain ⟨e,he⟩ := S.nonemptyE
  have ts : t<Fintype.card V := tr.trans_le ((S.uniformE e he) ▸ e.card_le_univ)
  obtain ⟨M₁,easy⟩ := eventually_eighth (C:=C) cpos t ht
  obtain ⟨M₂,rate⟩ := mapRate_valid cpos.le dpos B.card _ _ ts
  let M := max (max M₁ M₂) (max 1 (a*Fintype.card V))
  have bound : 1≤M := (le_max_left ..).trans (le_max_right ..)
  refine ⟨δ,dpos,d1,c1,M,bound,?_⟩
  intro N large
  have N₁ : M₁≤N := ((le_max_left ..).trans (le_max_left ..)).trans large
  have N₂ : M₂≤N := ((le_max_right ..).trans (le_max_left ..)).trans large
  have fit : a*Fintype.card V≤N := ((le_max_right ..).trans (le_max_right ..)).trans large
  have nn := bound.trans large
  let ρ := mapRate c δ B.card (Fintype.card V) t N
  let p := sampleRate B N ρ δ
  let X (ω : Finset (Atom B N)) := (selected B ω).card
  let Y (ω : Finset (Atom B N)) := (conflicts S a b (selected B ω)).card
  let Z (ω : Finset (Atom B N)) := ω.toRight.card
  have hp (z : Atom B N) : 0≤p z ∧ p z≤1 := by
    cases z with
    | inl _ => exact rate N N₂
    | inr _ => exact ⟨dpos.le,d1⟩
  have ex : average p (fun ω=>X ω)=c*(N:ℝ)^t := expected_X B dpos nn ts.le
  have ey : average p (fun ω=>Y ω)≤c*(N:ℝ)^t/4 := by
    have estimate := expected_conflicts_le S a b Λ δ Λpos dpos d1 nn ht ts.le fit (rate N N₂).2 (classify N)
    change average p (fun ω=>Y ω)≤C*(N:ℝ)^(t-1)+K*δ^2*(N:ℝ)^t at estimate
    have h : K*δ^2≤c/8 := hard
    linarith [easy N N₁,mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) t)]
  have ez : average p (fun ω=>Z ω)=(B.card:ℝ)*(c*(N:ℝ)^t)/Λ := by
    rw [show average p (fun ω=>(Z ω:ℝ))=(B.card:ℝ)*δ*(N:ℝ)^t from expected_Z S ρ δ]
    dsimp only [c]
    field_simp
  have bpos : (0:ℝ)<B.card := by exact_mod_cast card_pos.mpr danger
  have npos : (0:ℝ)<N := by exact_mod_cast nn
  exact simultaneous_choice p hp X Y Z (mul_pos cpos (pow_pos npos t)) bpos Λpos ex ey ez

theorem improvement_from_savings (S : Seed V r t) (ht : 2≤t) (tr : t<r)
    (old : Friendly S a b) (width : b+2≤a) (η : ℝ) (loss : 0<η)
    (classify : ∀N q,2≤q → q≤a → ∀(F : Fin q→Transversal V N) code,
      Recorded S a b F code → Saving (dangerous S b) t F) :
    FriendlyBound r t a (b+2) (S.ratio-η) := by
  by_cases clear : dangerous S b=∅
  · exact ⟨V,inferInstance,S,friendly_of_no_danger S old clear,by linarith⟩
  have jpos : (0:ℝ)<S.J.card := by exact_mod_cast card_pos.mpr (Packing.has_reserved S tr.le)
  obtain ⟨Λ,Λpos,ratio⟩ := choose_ratio_parameter (Nat.cast_nonneg S.E.card) jpos
    (Nat.cast_nonneg (dangerous S b).card) loss
  obtain ⟨δ,dpos,_,_,N,npos,all⟩ :=
    realization_from_savings S (by omega) tr (nonempty_iff_ne_empty.mpr clear) Λpos classify
  obtain ⟨ω,realized⟩ := all N le_rfl
  obtain ⟨survive,few⟩ := realized
  apply seed_of_realization S tr (by omega) old width η Λ Λpos ratio ω _ few
  have positive : 0<(Λ*δ)*(N:ℝ)^t/2 := div_pos (mul_pos (mul_pos Λpos dpos)
    (pow_pos (by exact_mod_cast npos) t)) (by norm_num)
  have strict := positive.trans_le survive
  exact_mod_cast (sub_pos.mp strict)

end
end BrownErdosSos.Alteration
