import EdgeInducibility.CycleResampling
import EdgeInducibility.CopyCounting
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Tactic.FinCases

namespace EdgeInducibility.Cycle
open SimpleGraph CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {W : Type*} [Fintype W] (H : SimpleGraph W)
abbrev C₅ := cycleGraph 5
abbrev Sample := C₅ ↪g H

def law (ne : Nonempty (Sample H)) : Law (Sample H) := uniform univ (univ_nonempty_iff.mpr ne)

theorem law_mass (ne : Nonempty (Sample H)) (x : Sample H) :
    (law H ne).mass x=(Fintype.card (Sample H):ℝ)⁻¹ := by simp [law]

theorem entropy_law (ne : Nonempty (Sample H)) : nats (law H ne)=log (labelled C₅ H) := by
  have pos : (0:ℝ)<Fintype.card (Sample H) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ne)
  simp only [nats,term,law_mass,log_inv,mul_neg,neg_neg,sum_const,card_univ,nsmul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ pos.ne',one_mul,labelled]

def rotate (i : Fin 5) : C₅ ≃g C₅ where
  toEquiv := Equiv.addLeft i
  map_rel_iff' := by intro a b; change (C₅.Adj (i+a) (i+b)) ↔ C₅.Adj a b
                     simp [C₅,cycleGraph_adj,add_sub_add_left_eq_sub]

def reflect (i : Fin 5) : C₅ ≃g C₅ where
  toFun x := i-x
  invFun x := i-x
  left_inv x := sub_sub_cancel i x
  right_inv x := sub_sub_cancel i x
  map_rel_iff' := by intro a b; change C₅.Adj (i-a) (i-b) ↔ C₅.Adj a b
                     simp [C₅,cycleGraph_adj,sub_sub_sub_cancel_left,or_comm]

def reindex (e : C₅ ≃g C₅) : Equiv.Perm (Sample H) where
  toFun f := e.toRelEmbedding.trans f
  invFun f := e.symm.toRelEmbedding.trans f
  left_inv f := RelEmbedding.ext (fun v => by change f (e (e.symm v))=f v; rw [e.apply_symm_apply])
  right_inv f := RelEmbedding.ext (fun v => by change f (e.symm (e v))=f v; rw [e.symm_apply_apply])

omit [Fintype W] in
@[simp] theorem reindex_apply (e : C₅ ≃g C₅) (f : Sample H) (i : Fin 5) : reindex H e f i=f (e i) := rfl
@[simp] theorem rotate_apply (i v : Fin 5) : rotate i v=i+v := rfl
@[simp] theorem reflect_apply (i v : Fin 5) : reflect i v=i-v := rfl

theorem symmetry (ne : Nonempty (Sample H)) (e : C₅ ≃g C₅) {α : Type*} [Fintype α]
    (x : Sample H → α) : push (law H ne) (fun a => x (reindex H e a))=push (law H ne) x := by
  have inv : push (law H ne) (reindex H e)=law H ne := by
    apply Law.ext_mass
    intro a
    simp [push_mass,law_mass,Equiv.apply_eq_iff_eq_symm_apply]
  exact (push_comp (law H ne) (reindex H e) x).symm.trans (congrArg (fun Q => push Q x) inv)

def triple (i : Fin 5) (x : Sample H) := (x (i+1),x (i+2),x (i+3))

theorem value_eq (ne : Nonempty (Sample H)) (i : Fin 5) :
    push (law H ne) (fun x => x i)=push (law H ne) (fun x => x 0) := by
  simpa using symmetry H ne (rotate i) (fun x => x 0)

theorem cond_eq (ne : Nonempty (Sample H)) (i : Fin 5) :
    given (law H ne) (fun x => x i) (triple H i)=given (law H ne) (fun x => x 0) (triple H 0) := by
  have eq1 := symmetry H ne (rotate i) (fun x => (triple H 0 x,x 0))
  have eq2 := symmetry H ne (rotate i) (triple H 0)
  unfold given
  simp only [triple,zero_add,reindex_apply,rotate_apply,add_zero] at eq1 eq2 ⊢
  rw [eq1]
  exact congrArg (fun Q => nats (push (law H ne) (fun x => ((x 1,x 2,x 3),x 0)))-nats Q) eq2

omit [Fintype W] in
private theorem constraints (i : Fin 5) (a b : Sample H) (agree : triple H i a=triple H i b) :
    H.Adj (b i) (a (i+1)) ∧ ¬H.Adj (b i) (a (i+2)) ∧ ¬H.Adj (b i) (a (i+3)) := by
  obtain ⟨e₁,e₂,e₃⟩ := Prod.mk.inj agree |>.imp_right Prod.mk.inj
  rw [show a (i+1)=b (i+1) from e₁,show a (i+2)=b (i+2) from e₂,show a (i+3)=b (i+3) from e₃]
  simp only [b.map_rel_iff]
  exact (show ∀ i : Fin 5, C₅.Adj i (i+1) ∧ ¬C₅.Adj i (i+2) ∧ ¬C₅.Adj i (i+3) by decide) i

/-- Claim 5.4 for the actual uniformly sampled induced cycle, in nats. -/
theorem claim5_4 (ne : Nonempty (Sample H)) :
    log 5+given (law H ne) (fun x => x 0) (triple H 0) ≤ nats (push (law H ne) (fun x => x 0)) := by
  apply (show (Fintype.card (Fin 5):ℝ)=5 by norm_num) ▸ resample_bound (law H ne) (triple H)
    (fun i f => f i) _ (value_eq H ne) _ (cond_eq H ne)
  intro i j a b c ab ac same
  obtain ⟨yes,not₂,not₃⟩ := constraints H i a b ab
  obtain ⟨yes',not₂',not₃'⟩ := constraints H j a c ac
  rw [←same] at yes' not₂' not₃'
  by_contra e
  have positions : ∀ i j : Fin 5, i≠j → i+1=j+2 ∨ i+1=j+3 ∨ j+1=i+2 ∨ j+1=i+3 := by decide
  rcases positions i j e with h|h|h|h
  · exact not₂' (h ▸ yes)
  · exact not₃' (h ▸ yes)
  · exact not₂ (h ▸ yes')
  · exact not₃ (h ▸ yes')

end
end EdgeInducibility.Cycle
