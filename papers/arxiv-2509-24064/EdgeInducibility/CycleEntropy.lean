import EdgeInducibility.CycleSwap
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace EdgeInducibility.Cycle
open CliquePowers.Entropy SimpleGraph Finset Real
open scoped Classical
noncomputable section
variable {W : Type*} [Fintype W] (H : SimpleGraph W)

def ent {X : Type*} [Fintype X] (P : Law (Sample H)) (x : Sample H→X) := nats (push P x)

private theorem cyclic_step {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (ne : Nonempty (Sample H)) (tail : Sample H→X) (prev : Sample H→X) (next : Sample H→Y)
    (first : Sample H→Z) (shift : ∀ x,prev (reindex H (rotate 1) x)=tail x)
    (same : ∀x y, (tail x,first x)=(tail y,first y) ↔ next x=next y) :
    given (law H ne) first tail=ent H (law H ne) next-ent H (law H ne) prev := by
  unfold given ent
  rw [nats_fibers _ _ _ same]
  have h := symmetry H ne (rotate 1) prev
  simpa only [shift] using congrArg (fun Q => nats (push (law H ne) next)-nats Q) h

/-- Source chain rule, the two disjoint mixtures and dropping conditioning. -/
theorem entropy_ratio (ne : Nonempty (Sample H)) :
    2*nats (law H ne)+log 250 ≤ 5*ent H (law H ne) (fun x => (x 0,x 1)) := by
  let P := law H ne
  let v (i : Fin 5) (x : Sample H) := x i
  let e (x : Sample H) := (x 0,x 1)
  let a (x : Sample H) := (x 0,x 1,x 2)
  let b (x : Sample H) := (x 0,x 1,x 2,x 3)
  let c (x : Sample H) := (x 0,x 1,x 2,x 3,x 4)
  let t₂ (x : Sample H) := (x 1,x 2)
  let t₃ := triple H 0
  let t₄ (x : Sample H) := (x 1,x 2,x 3,x 4)
  have h₁ := cyclic_step H ne (v 1) (v 0) e (v 0) (fun _ => rfl)
    (by intro x y; simp only [e,v,Prod.mk.injEq]; tauto)
  have h₂ := cyclic_step H ne t₂ e a (v 0) (fun _ => rfl)
    (by intro x y; simp only [a,v,t₂,Prod.mk.injEq]; tauto)
  have h₃ := cyclic_step H ne t₃ a b (v 0) (fun _ => rfl)
    (by intro x y; change ((x 1,x 2,x 3),x 0)=((y 1,y 2,y 3),y 0) ↔ b x=b y
        simp only [b,Prod.mk.injEq]; tauto)
  have h₄ := cyclic_step H ne t₄ b c (v 0) (fun _ => rfl)
    (by intro x y; simp only [c,t₄,v,Prod.mk.injEq]; tauto)
  have full : ent H P c=nats P := nats_push_inj P c (by
    intro x y eq
    simp only [c,Prod.mk.injEq] at eq
    ext i
    fin_cases i <;> tauto)
  have drop₂ : given P (v 0) t₂≤given P (v 0) (v 1) := KKEntropy.given_finer P _ _ _ (fun _ _ eq => congrArg Prod.fst eq)
  have drop₄ : given P (v 0) t₄≤given P (v 0) t₃ := KKEntropy.given_finer P _ _ _
    (fun x y eq => by change (x 1,x 2,x 3)=(y 1,y 2,y 3); simp only [t₄,Prod.mk.injEq] at *; tauto)
  have mix₂ := claim5_3 H ne
  have mix₅ := claim5_4 H ne
  have two : given P (v 0) t₄+log 2 ≤ given P (v 0) (v 1) :=
    (add_le_add mix₂.1 (le_refl (log 2))).trans mix₂.2
  have five : log 5+given P (v 0) t₃≤ent H P (v 0) := mix₅
  have logs : log (250:ℝ)=log 2+3*log 5 := by
    rw [show (250:ℝ)=2*5^3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]; norm_num
  change 2*nats P+log 250≤5*ent H P e
  change given P (v 0) (v 1)=_ at h₁
  change given P (v 0) t₂=_ at h₂
  change given P (v 0) t₃=_ at h₃
  change given P (v 0) t₄=_ at h₄
  rw [logs]
  linarith

private theorem oriented_edge_bound (ne : Nonempty (Sample H)) :
    ent H (law H ne) (fun x => (x 0,x 1)) ≤ log (2*(H.edgeFinset.card:ℝ)) := by
  let P := law H ne
  let dart (x : Sample H) : H.Dart := ⟨(x 0,x 1),x.map_rel_iff.mpr (by decide : C₅.Adj 0 1)⟩
  let D := push P dart
  have equal : ent H P (fun x => (x 0,x 1))=nats D := nats_fibers P _ dart
    (fun x y => ⟨fun h => by ext <;> first | exact congrArg Prod.fst h | exact congrArg Prod.snd h,
      fun h => congrArg SimpleGraph.Dart.toProd h⟩)
  rw [equal]
  apply (support_bound D).1.trans
  have cap := card_le_univ (support D)
  rw [dart_card_eq_twice_card_edges] at cap
  exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty D))) (by exact_mod_cast cap)

/-- Finite bound on the labelled induced copies of the five-cycle. -/
theorem finite_bound : 250*(labelled C₅ H:ℝ)^2 ≤ (2*(H.edgeFinset.card:ℝ))^5 := by
  rcases isEmpty_or_nonempty (Sample H) with empty|ne
  · simp only [labelled,Fintype.card_of_isEmpty,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    positivity
  have hp : (0:ℝ)<labelled C₅ H := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ne)
  have hm : (0:ℝ)<2*H.edgeFinset.card := by
    let x := Classical.choice ne
    have ed : s(x 0,x 1)∈H.edgeFinset := H.mem_edgeFinset.mpr (x.map_rel_iff.mpr (by decide : C₅.Adj 0 1))
    have pos := card_pos.mpr ⟨_,ed⟩
    positivity
  have h := (entropy_ratio H ne).trans (mul_le_mul_of_nonneg_left (oriented_edge_bound H ne) (by norm_num))
  rw [entropy_law] at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
  push_cast
  linarith

end
end EdgeInducibility.Cycle
