import EvenDegeneracy.RemovalTailWords
import EvenDegeneracy.ConditionalRounds

namespace EvenDegeneracy.UW.Prefix
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

/-- A positive cell of the removal observation fixes the original partial revelation.
Within that cell, any event can be replaced by its fixed-history expression. -/
theorem transfer_record (A P : Finset V) (covers : ∀v∈F.targets,v∈P) (aP : A⊆P)
    {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (info : SimpleGraph A × (↥A→Bit) × Bit)
    (init : 0<prob (graphLaw V p hp hq) (fun H=>revealed A H=info))
    (E U T : SimpleGraph V→Prop) (cell : E=F.sameRecord A P)
    (live : 0<prob (partiallyRevealed p hp hq A info init) E)
    (eq : ∀H,E H → (U H↔T H)) {q : ℝ}
    (bound : ∀ Hinit : 0<prob (graphLaw V p hp hq) (fun H=>revealed A H=revealed A F.G),
      ∀Hlive : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) Hinit) (F.sameRecord A P),
        prob (condition _ _ Hlive) T≤q) :
    prob (condition _ _ live) U≤q := by
  subst E
  have compatible : revealed A F.G=info := by
    by_contra diff
    have impossible (H : SimpleGraph V) : ¬(F.sameRecord A P H ∧ revealed A H=info) :=
      fun h=>diff ((F.readout_reveals A P covers aP H h.1).symm.trans h.2)
    change 0<prob (condition _ _ init) _ at live
    rw [prob_condition] at live
    simp [prob,impossible] at live
  subst info
  apply le_trans _ (bound init live)
  rw [prob_condition,prob_condition]
  have same : (fun H=>U H∧F.sameRecord A P H)=(fun H=>T H∧F.sameRecord A P H) := by
    funext H
    exact propext ⟨fun h=>⟨(eq H h.2).mp h.1,h.2⟩,fun h=>⟨(eq H h.2).mpr h.1,h.2⟩⟩
  rw [same]

section
variable (D : Schedule V s) {t : ℕ} (lt : t<D.targets.length) (A P : Finset V)
  (covers : ∀v∈F.targets,v∈P) (aP : A⊆P) {p : ℝ} (hp : 0≤p) (hq : p≤1)
  (info : SimpleGraph A × (↥A→Bit) × Bit) (init : 0<prob (graphLaw V p hp hq) (fun H=>revealed A H=info))
  (E : SimpleGraph V→Prop) (cell : E=F.sameRecord A P)
  (live : 0<prob (partiallyRevealed p hp hq A info init) E)
  (hist : ∀H,E H→D.history t H=F.tr) {q : ℝ}

include covers aP cell hist

theorem transfer_pivot (d : Bit)
    (bound : ∀ Hinit : 0<prob (graphLaw V p hp hq) (fun H=>revealed A H=revealed A F.G),
      ∀Hlive : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) Hinit) (F.sameRecord A P),
        prob (condition _ _ Hlive) (fun H=>edgeParity H (star D.targets[t] F.left)=d)≤q) :
    prob (condition _ _ live) (fun H=>roundBit (D.next lt H)=d)≤q := by
  apply F.transfer_record A P covers aP hp hq info init E _ _ cell live _ bound
  intro H e
  unfold Schedule.next
  rw [hist H e,parity_round]
  rfl

theorem transfer_fail (blocks_eq : D.blocks=F.B)
    (bound : ∀ Hinit : 0<prob (graphLaw V p hp hq) (fun H=>revealed A H=revealed A F.G),
      ∀Hlive : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) Hinit) (F.sameRecord A P),
        prob (condition _ _ Hlive) (fun H=>(round H F.B F.hs F.left F.order.length D.targets[t]).move=.failed)≤q) :
    prob (condition _ _ live) (fun H=>(D.next lt H).move=.failed)≤q := by
  apply F.transfer_record A P covers aP hp hq info init E _ _ cell live _ bound
  intro H e
  unfold Schedule.next
  rw [hist H e,blocks_eq]
  rfl

end
end
end EvenDegeneracy.UW.Prefix
