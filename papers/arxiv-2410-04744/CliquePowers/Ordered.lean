import CliquePowers.OrderedTuple
import CliquePowers.EntropyDecrement

namespace CliquePowers
open Finset Real Entropy
noncomputable section
namespace Ordered
variable {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Finset V)} {t : ℕ}

def law (ne : Nonempty (Ordered F t)) : Law (Ordered F t) := by
  classical
  exact Entropy.uniform univ (Finset.univ_nonempty_iff.mpr ne)

omit [Fintype V] in
theorem law_mass (ne : Nonempty (Ordered F t)) (w : Ordered F t) :
    (law ne).mass w=(Fintype.card (Ordered F t):ℝ)⁻¹ := by
  classical
  simp [law,uniform_mass]

def reindex (e : Equiv.Perm (Fin t)) : Equiv.Perm (Ordered F t) :=
  Equiv.sigmaCongrRight fun _ => Equiv.equivCongr e.symm (Equiv.refl _)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem reindex_tuple (e : Equiv.Perm (Fin t)) (w : Ordered F t) (i : Fin t) :
    tuple (reindex e w) i=tuple w (e i) := rfl

omit [Fintype V] in
theorem law_reindex (ne : Nonempty (Ordered F t)) (e : Equiv.Perm (Fin t)) :
    push (law ne) (reindex e)=law ne := by
  classical
  apply Law.ext_mass
  intro y
  simp [push_mass,law_mass,Equiv.apply_eq_iff_eq_symm_apply]

omit [Fintype V] in
theorem nats_law (ne : Nonempty (Ordered F t)) :
    nats (law ne)=log (Fintype.card (Ordered F t)) := by
  classical
  have pos := (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ne) : (0:ℝ)<Fintype.card (Ordered F t))
  simp only [nats,term,law_mass,log_inv,mul_neg,neg_neg,sum_const,card_univ,nsmul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]

/-- The cardinality and entropy of the uniformly sampled tuple agree:
every member has exactly t! orderings when the family is t-uniform. -/
theorem prefix_full (ne : Nonempty (Ordered F t)) (uniform : Uniform F t) :
    prefixH (law ne) tuple t = log ((t.factorial:ℝ)*F.card) := by
  rw [prefixH_full,nats_push_inj _ _ tuple_distinguishes,nats_law,card uniform,Nat.cast_mul]

theorem exchangeable_pair (ne : Nonempty (Ordered F t)) (i j : Fin t) (adj : j.val=i.val+1) :
    push (law ne) (fun w => (observed (tuple w) i.val,tuple w i)) =
      push (law ne) (fun w => (observed (tuple w) i.val,tuple w j)) := by
  classical
  let s := Equiv.swap i j
  let f (w : Ordered F t) := (observed (tuple w) i.val,tuple w i)
  have eq (w : Ordered F t) : f (reindex s w)=(observed (tuple w) i.val,tuple w j) := by
    apply Prod.ext
    · funext a
      by_cases h : a.val < i.val
      · have hi : a≠i := by intro ha; subst a; omega
        have hj : a≠j := by intro ha; subst a; omega
        simp [f,observed,h,s,Equiv.swap_apply_of_ne_of_ne hi hj]
      · simp [f,observed,h]
    · simp [f,s]
  calc
    _ = push (push (law ne) (reindex s)) f := by rw [law_reindex]
    _ = _ := by rw [push_comp]; congr 1; funext w; exact eq w

def size (ne : Nonempty (Ordered F t)) (i : Fin t) : ℝ := exp (stepH (law ne) tuple i)

theorem size_pos (ne : Nonempty (Ordered F t)) (i : Fin t) : 0<size ne i := exp_pos _

/-- Products of the entropy sizes telescope to the entropy of the observed prefix. -/
theorem size_product_prefix (ne : Nonempty (Ordered F t)) (a : ℕ) (ha : a≤t) :
    ∏ i : Fin a, size ne (Fin.castLE ha i) = exp (prefixH (law ne) tuple a) := by
  induction a with
  | zero => simp [prefixH_zero]
  | succ a ih =>
    rw [Fin.prod_univ_castSucc]
    have prev := ih (Nat.le_of_succ_le ha)
    rw [show (∏ i : Fin a,size ne (Fin.castLE ha i.castSucc))=exp (prefixH (law ne) tuple a) from prev]
    simp only [size,←exp_add,stepH_eq,Fin.val_castLE,Fin.val_last]
    congr 1
    ring

/-- Equation (1) in Section 3 and the analogous ordered count in Appendix A. -/
theorem ordered_product (ne : Nonempty (Ordered F t)) (h : Uniform F t) :
    ∏ i : Fin t,size ne i = (t.factorial:ℝ)*F.card := by
  have pos : 0<(t.factorial:ℝ)*F.card := by
    rw [←Nat.cast_mul,←card h]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ne)
  simpa only [Fin.castLE_refl,prefix_full ne h,exp_log pos] using size_product_prefix ne t le_rfl

theorem segment_eq_iff (v w : Ordered F t) (a m : ℕ) (bound : a+m≤t) :
    segment v a m bound=segment w a m bound ↔
      ∀ i : Fin t,a ≤ i.val → i.val<a+m → tuple v i=tuple w i := by
  constructor
  · intro h i hi small
    let j : Fin m := ⟨i.val-a,by omega⟩
    have val := congrFun (congrArg tuple h) j
    change tuple v ⟨a+(i.val-a),_⟩=tuple w ⟨a+(i.val-a),_⟩ at val
    have eq : (⟨a+(i.val-a),by omega⟩:Fin t)=i := Fin.ext (by dsimp; omega)
    simpa only [eq] using val
  · intro same; apply tuple_distinguishes; funext i
    exact same ⟨a+i.val,by omega⟩ (by dsimp; omega) (by dsimp; omega)

theorem prefix_segment (ne : Nonempty (Ordered F t)) (j : ℕ) (hj : j≤t) :
    prefixH (law ne) tuple j=nats (push (law ne) (fun w => segment w 0 j (by omega))) := by
  apply nats_fibers
  intro v w
  simp [observed_eq_iff,segment_eq_iff]

theorem joint_segments (ne : Nonempty (Ordered F t)) {j r : ℕ} (hj : j≤r) (hr : r≤t) :
    prefixH (law ne) tuple r=nats (push (law ne)
      (fun w => (segment w 0 j (by omega),segment w j (r-j) (by omega)))) := by
  apply nats_fibers
  intro v w
  simp only [observed_eq_iff,Prod.mk.injEq,segment_eq_iff,zero_add,Nat.zero_le,forall_const]
  have eq : j+(r-j)=r := by omega
  rw [eq]
  exact ⟨fun h => ⟨fun i hi => h i (by omega),fun i _ hi => h i hi⟩,fun ⟨h₁,h₂⟩ i hi =>
    if small : i.val<j then h₁ i small else h₂ i (by omega) hi⟩

end Ordered
end
end CliquePowers
