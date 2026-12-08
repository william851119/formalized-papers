import TightJoints.ComponentMultiplicity
import Mathlib.Data.Fintype.Quotient

namespace TightJoints.Multiplicity.Support
open Finset
open scoped Classical
noncomputable section
variable {P V : Type*} (w : P→V→ℝ)

def Adjacent (p q : P) := ∃ v,0<w p v ∧ 0<w q v
abbrev Component := Quotient (Relation.EqvGen.setoid (Adjacent w))
def part (p : P) : Component w := Quotient.mk _ p
abbrev Member (c : Component w) := {p // part w p=c}
def active (c : Component w) (v : V) := ∃ p : Member w c,0<w p.val v

instance (c : Component w) : Nonempty (Member w c) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep c
  exact ⟨⟨p,rfl⟩⟩

theorem same_part {p q : P} (adj : Adjacent w p q) : part w p=part w q :=
  Quotient.sound (Relation.EqvGen.rel _ _ adj)

theorem active_unique {c c' : Component w} {v : V} (h : active w c v) (h' : active w c' v) : c=c' := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact p.property.symm.trans ((same_part w ⟨v,hp,hq⟩).trans q.property)

/-- A proper nonempty cut inside a component has a shared variety with
positive marginal mass on each side. -/
theorem connected (c : Component w) [Fintype P] (S : Finset (Member w c))
    (live : S.Nonempty) (proper : S≠univ) :
    ∃ p∈S,∃ q∉S,∃ v,0<w p.val v ∧ 0<w q.val v := by
  classical
  by_contra missing
  let test (p : P) := ∃ h : part w p=c,(⟨p,h⟩ : Member w c)∈S
  have move {p q : P} (adj : Adjacent w p q) (a : test p) : test q := by
    obtain ⟨hp,inS⟩ := a
    have hq := (same_part w adj).symm.trans hp
    refine ⟨hq,?_⟩
    by_contra out
    exact missing ⟨⟨p,hp⟩,inS,⟨q,hq⟩,out,adj⟩
  have respect {p q : P} (chain : Relation.EqvGen (Adjacent w) p q) : test p ↔ test q := by
    induction chain with
    | rel p q h =>
      obtain ⟨v,hp,hq⟩ := h
      exact ⟨move ⟨v,hp,hq⟩,move ⟨v,hq,hp⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  obtain ⟨p,hp⟩ := live
  apply proper
  apply eq_univ_of_forall
  intro q
  have same : part w p.val=part w q.val := p.property.trans q.property.symm
  obtain ⟨_,hq⟩ := (respect (Quotient.exact same)).mp ⟨p.property,hp⟩
  exact hq

def localDegree (deg : V→ℝ) (c : Component w) (v : V) := if active w c v then deg v else 0

theorem budget [Fintype P] (deg : V→ℝ) (pos : ∀v,0≤deg v) (v : V) :
    ∑ c : Component w,localDegree w deg c v≤deg v := by
  classical
  by_cases live : ∃ c,active w c v
  · obtain ⟨c,hc⟩ := live
    rw [sum_eq_single c]
    · simp [localDegree,hc]
    · intro c' _ ne
      exact if_neg (fun h => ne (active_unique w h hc))
    · simp
  · have zero (c) : ¬active w c v := fun h => live ⟨c,h⟩
    simpa [localDegree,zero] using pos v

theorem sum_parts [Fintype P] (ω : P→ℝ) :
    (∑ c : Component w,∑ p : Member w c,ω p.val)=∑ p,ω p := by
  let e : (Σ c : Component w,Member w c) ≃ P :=
    Equiv.ofBijective (fun a => a.2.val) ⟨by
      rintro ⟨c,⟨p,hp⟩⟩ ⟨b,⟨q,hq⟩⟩ eq
      obtain rfl : p=q := eq
      cases hp
      cases hq
      rfl,fun p => ⟨⟨part w p,p,rfl⟩,rfl⟩⟩
  have eq := e.sum_comp ω
  rw [Fintype.sum_sigma] at eq
  exact eq

variable [Fintype V] {I : Type*} [Fintype I]

def classDegree [Fintype P] (kind : V→I) (deg : V→ℝ) (c : Component w) (i : I) :=
  ∑ v∈univ.filter (kind ·=i),localDegree w deg c v

omit [Fintype V] in
theorem localDegree_nonneg (deg : V→ℝ) (nonneg : ∀ v,0≤deg v) (c : Component w) (v : V) :
    0≤localDegree w deg c v := by unfold localDegree; split <;> simp [nonneg]

omit [Fintype I] in
theorem classDegree_pos [Fintype P] (kind : V→I) (deg : V→ℝ) (pos : ∀v,0<deg v)
    (mass : ∀ p i,0<∑ v∈univ.filter (kind ·=i),w p v) (c : Component w) (i : I) :
    0<classDegree w kind deg c i := by
  let p := Classical.arbitrary (Member w c)
  have has : ∃ v∈univ.filter (kind ·=i),0<w p.val v := by
    by_contra! bad
    exact (mass p.val i).not_ge (sum_nonpos bad)
  obtain ⟨v,hv,h⟩ := has
  have activeAt : active w c v := ⟨p,h⟩
  have lower := single_le_sum (f:=localDegree w deg c)
    (fun v _ => localDegree_nonneg w deg (fun l => (pos l).le) c v) hv
  exact (show 0<localDegree w deg c v by simpa [localDegree,activeAt] using pos v).trans_le lower

omit [Fintype I] in
theorem classBudget [Fintype P] (kind : V→I) (deg : V→ℝ) (pos : ∀v,0≤deg v) (i : I) :
    ∑ c:Component w,classDegree w kind deg c i ≤ ∑ v∈univ.filter (kind ·=i),deg v := by
  unfold classDegree
  rw [sum_comm]
  exact sum_le_sum fun v _ => budget w deg pos v

end
end TightJoints.Multiplicity.Support
