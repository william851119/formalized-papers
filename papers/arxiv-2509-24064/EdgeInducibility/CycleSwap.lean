import EdgeInducibility.CycleSample

namespace EdgeInducibility.Cycle
open CliquePowers.Entropy EntropyTuran.Mixture SimpleGraph Finset Real
open scoped Classical
noncomputable section
variable {W : Type*} [Fintype W] (H : SimpleGraph W)

private def swapWord (b : Bool) (x : Sample H) : (W × W × W) × W :=
  if b then ((x 0,x 3,x 2),x 1) else ((x 0,x 2,x 3),x 1)

/-- The two disjoint quadruple laws in the proof of Claim 5.3. -/
theorem swap_bound (ne : Nonempty (Sample H)) :
    given (law H ne) (fun x => x 1) (fun x => (x 0,x 2,x 3)) + log 2 ≤
      given (law H ne) (fun x => x 1) (fun x => x 0) := by
  let P := law H ne
  let S (b : Bool) := push P (swapWord H b)
  let A := push P (fun x => (x 0,x 2,x 3))
  let B := push P (fun x => (x 0,x 1))
  let C := push P (fun x => x 0)
  have ent (b : Bool) : nats (S b)=nats (S false) := by
    cases b
    · rfl
    · apply nats_fibers; intro a b; simp only [swapWord,ite_true,Bool.false_eq_true,ite_false,Prod.mk.injEq]; tauto
  have dis : ∀ i j z, 0<(S i).mass z → 0<(S j).mass z → i=j := by
    have diff (z : (W×W×W)×W) (a : 0<(S false).mass z) (b : 0<(S true).mass z) : False := by
      obtain ⟨x,rfl,_⟩ := (push_mass_pos_iff ..).mp a
      obtain ⟨y,eq,_⟩ := (push_mass_pos_iff ..).mp b
      change ((y 0,y 3,y 2),y 1)=((x 0,x 2,x 3),x 1) at eq
      have one := congrArg Prod.snd eq
      have other := congrArg (fun w : (W×W×W)×W => w.1.2.1) eq
      have adj := x.map_rel_iff.mpr (show C₅.Adj 1 2 by decide)
      change y 1=x 1 at one
      change y 3=x 2 at other
      rw [←one,←other,y.map_rel_iff] at adj
      exact (show ¬C₅.Adj 1 3 by decide) adj
    intro i j z a b
    cases i <;> cases j <;> first | rfl | exact (diff z a b).elim | exact (diff z b a).elim
  have margin₁ (b : Bool) : push (S b) Prod.fst=A := by
    dsimp only [S,A]
    rw [push_comp]
    cases b
    · rfl
    · exact symmetry H ne (reflect 0) (fun x => (x 0,x 2,x 3))
  have margin₂ (b : Bool) : push (S b) (fun z => (z.1.1,z.2))=B := by
    dsimp only [S,B]; rw [push_comp]; cases b <;> rfl
  have margin₃ (b : Bool) : push (S b) (fun z => z.1.1)=C := by
    dsimp only [S,C]; rw [push_comp]; cases b <;> rfl
  obtain ⟨w,gain⟩ := disjoint_gain S _ ent dis
  let M := mixture w S
  have cap := KKEntropy.given_finer M Prod.snd (fun z => z.1.1) Prod.fst
    (fun _ _ eq => congrArg Prod.fst eq)
  have whole : nats (push M (fun z => (z.1,z.2)))=nats M := nats_push_inj _ _ (fun _ _ h => h)
  unfold given at cap
  change nats (push M (fun z => (z.1,z.2))) - nats (push M Prod.fst) ≤
    nats (push M (fun z => (z.1.1,z.2))) - nats (push M (fun z => z.1.1)) at cap
  rw [whole,common_marginal w S _ _ margin₁, common_marginal w S _ _ margin₂,
    common_marginal w S _ _ margin₃] at cap
  change log (Fintype.card Bool)+nats (S false)≤nats M at gain
  norm_num at gain
  change nats (S false)-nats A+log 2≤nats B-nats C
  linarith

/-- Claim 5.3. Dropping the fourth vertex and then mixing the two orders
yields the logarithmic loss in the entropy of the missing vertex. -/
theorem claim5_3 (ne : Nonempty (Sample H)) :
    let P := law H ne
    given P (fun x => x 0) (fun x => (x 1,x 2,x 3,x 4)) ≤
      given P (fun x => x 0) (fun x => (x 1,x 2,x 4)) ∧
    given P (fun x => x 0) (fun x => (x 1,x 2,x 4))+log 2 ≤
      given P (fun x => x 0) (fun x => x 1) := by
  let P := law H ne
  constructor
  · exact KKEntropy.given_finer P _ _ _ (fun a b h => by simp only [Prod.mk.injEq] at *; tauto)
  · have cap := swap_bound H ne
    have joint := symmetry H ne (rotate 1) (fun x => ((x 1,x 2,x 4),x 0))
    have mar := symmetry H ne (rotate 1) (fun x => (x 1,x 2,x 4))
    have j' := symmetry H ne (reflect 1) (fun x => (x 1,x 0))
    have m' := symmetry H ne (reflect 1) (fun x => x 1)
    have eq₁ := nats_fibers P (fun x => ((x 0,x 2,x 3),x 1)) (fun x => ((x 2,x 3,x 0),x 1))
      (by intro a b; simp only [Prod.mk.injEq]; tauto)
    have eq₂ := nats_fibers P (fun x => (x 0,x 2,x 3)) (fun x => (x 2,x 3,x 0))
      (by intro a b; simp only [Prod.mk.injEq]; tauto)
    change push P (fun x => ((x 2,x 3,x 0),x 1))=_ at joint
    change push P (fun x => (x 2,x 3,x 0))=_ at mar
    change push P (fun x => (x 0,x 1))=_ at j'
    change push P (fun x => x 0)=_ at m'
    unfold given at cap ⊢
    rw [←joint,←mar,←j',←m']
    linarith

end
end EdgeInducibility.Cycle
