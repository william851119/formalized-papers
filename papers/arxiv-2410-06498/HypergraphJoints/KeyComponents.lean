import HypergraphJoints.BalanceObjective
import HypergraphJoints.Allocation
import TightJoints.SupportComponents

namespace HypergraphJoints.Pattern.Configuration
open Finset Real TightJoints.Multiplicity.Support
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} [∀i,Fintype (L i)] (C : Configuration K H P L)

/-- Restrict the marked points while retaining the complete labeled flat families. -/
def restrict (S : Set P) : Configuration K H S L where
  point p := C.point p.val
  point_injective := C.point_injective.comp Subtype.val_injective
  flat := C.flat
  flat_dimension := C.flat_dimension
  flat_nonempty := C.flat_nonempty
  joint p := C.joint p.val

omit [∀i,Fintype (L i)] in
/-- Theorem 3.1 for disconnected inputs. Components use disjoint sets of flat labels.
An incident flat never used at a point can be assigned zero there. -/
theorem key_of_connected {w : H.Edge→ℝ} (W : P→ℝ) (wp : ∀p,0<W p)
    (mass : (∑p,W p) ≤ (d.factorial:ℝ)⁻¹)
    (connected : ∀ (S : Set P) [Fintype S] [Nonempty S], (C.restrict S).Connected →
      ∀ W' : S→ℝ, (∀p,0<W' p) → (∑p,W' p)≤(d.factorial:ℝ)⁻¹ →
      ∃ b, Allocates (C.restrict S) w W' b) : ∃ b, Allocates C w W b := by
  let u (p : P) (z : Σ i,L i) : ℝ := if C.Used p z then 1 else 0
  have useIff (p z) : 0<u p z ↔ C.Used p z := by by_cases h : C.Used p z <;> simp [u,h]
  have conn (c : Component u) : (C.restrict {p | part u p=c}).Connected := by
    intro A live proper
    obtain ⟨p,hp,q,hq,z,yes,no⟩ := TightJoints.Multiplicity.Support.connected u c A live proper
    exact ⟨p,hp,q,hq,z,(useIff p.val z).mp yes,(useIff q.val z).mp no⟩
  have bound (c : Component u) : (∑ p : Member u c,W p.val) ≤ (d.factorial:ℝ)⁻¹ := by
    apply le_trans _ mass
    rw [←sum_parts u W]
    exact single_le_sum (f := fun c => ∑ p : Member u c,W p.val)
      (fun c _ => sum_nonneg (fun (p : Member u c) _ => (wp p.val).le)) (mem_univ c)
  have each (c : Component u) : ∃ b,Allocates (C.restrict {p | part u p=c}) w (fun p => W p.val) b :=
    @connected {p | part u p=c} (inferInstanceAs (Fintype (Member u c))) (inferInstanceAs (Nonempty (Member u c)))
      (conn c) _ (fun p => wp p.val) (bound c)
  choose B ok using each
  let b (p : P) (i : Fin r) (l : L i) : ℝ := if C.Used p ⟨i,l⟩ then B (part u p) ⟨p,rfl⟩ i l else 0
  have atMember (c : Component u) (p : Member u c) (i l) : b p.val i l =
      (if C.Used p.val ⟨i,l⟩ then B c p i l else 0) := by
    obtain ⟨p,rfl⟩ := p
    rfl
  refine ⟨b,⟨fun p i l => ?_,fun p i l h => ?_,fun p T forms => ?_,fun i l => ?_⟩⟩
  · dsimp only [b]; split
    · exact (ok _).nonneg _ _ _
    · exact le_rfl
  · exact if_neg (fun used => h (used.incident C))
  · have used (e : H.Edge) : C.Used p ⟨e.1,T e⟩ := ⟨⟨T,forms⟩,e.2,rfl⟩
    simpa only [b,used,if_true] using (ok (part u p)).joint ⟨p,rfl⟩ T forms
  · let deg (z : Σi,L i) : ℝ := ((H.dim z.1).factorial:ℝ)⁻¹
    rw [←sum_parts u (fun p => b p i l)]
    apply le_trans _ (TightJoints.Multiplicity.Support.budget u deg (fun _ => by dsimp [deg]; positivity) ⟨i,l⟩)
    apply sum_le_sum
    intro c _
    by_cases activeHere : active u c ⟨i,l⟩
    · rw [localDegree,if_pos activeHere]
      apply le_trans _ ((ok c).flat i l)
      apply sum_le_sum
      intro p _
      rw [atMember]
      split
      · exact le_rfl
      · exact (ok c).nonneg _ _ _
    · have unused (p : Member u c) : ¬C.Used p.val ⟨i,l⟩ := fun h => activeHere ⟨p,(useIff _ _).mpr h⟩
      simp only [atMember,unused,if_false,sum_const_zero,localDegree,activeHere,le_refl]

end
end HypergraphJoints.Pattern.Configuration
