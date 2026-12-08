import EntropyTuran.Tents.Gluing
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic

namespace EntropyTuran
open CliquePowers.Entropy Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

private def prepend {n : ℕ} (z : (Fin n → V) × V) : Fin (n+1) → V := Fin.cons z.2 z.1

omit [Fintype V] in
private theorem prepend_injective (n : ℕ) : Function.Injective (prepend (V:=V) (n:=n)) := by
  intro a b eq
  exact Prod.ext (funext (fun i => congrFun eq i.succ)) (congrFun eq 0)

private theorem first_law {n : ℕ} (R : Law ((Fin n → V) × V)) :
    push (push R prepend) (fun x => x 0) = push R Prod.snd := by rw [push_comp]; rfl

private theorem tail_law {n : ℕ} (R : Law ((Fin n → V) × V)) (i : Fin n) :
    push (push R prepend) (fun x => x i.succ) = push (push R Prod.fst) (fun x => x i) := by
  rw [push_comp,push_comp]; rfl

private theorem independent_word (Q : Law V) (n : ℕ) :
    ∃ P : Law (Fin (n+1) → V), (∀ i, push P (fun x => x i) = Q) ∧
      nats P = ((n:ℝ)+1)*nats Q := by
  induction n with
  | zero =>
    let f (v : V) (_ : Fin 1) := v
    refine ⟨push Q f,fun i => ?_,?_⟩
    · rw [push_comp]
      apply Law.ext_mass
      intro v
      change (push Q id).mass v = Q.mass v
      rw [push_mass]
      exact (sum_ite_eq' univ v Q.mass).trans (if_pos (mem_univ v))
    · rw [nats_push_inj Q f (fun _ _ eq => congrFun eq 0)]
      simp
  | succ n ih =>
    obtain ⟨P,marg,ent⟩ := ih
    let R := joint P (fun _ => Q)
    have snd : push R Prod.snd = Q := by
      apply Law.ext_mass
      intro v
      change (mixture P (fun _ => Q)).mass v = _
      rw [mixture_mass,←sum_mul,P.total,one_mul]
    refine ⟨push R prepend,fun i => Fin.cases ((first_law R).trans snd)
      (fun j => (tail_law R j).trans (by rw [show push R Prod.fst = P from Tents.joint_fst ..]; exact marg j)) i,?_⟩
    rw [nats_push_inj R _ (prepend_injective _),show nats R = _ from joint_entropy P (fun _ => Q),
      ←sum_mul,P.total,one_mul,ent,Nat.cast_succ]
    ring

/-- Claim 4.1. Sample all the earlier vertices independently given the center,
and sample the later vertices from the common marginal independently. -/
theorem claim4_1 (G : SimpleGraph V) (μ : Law (V × V)) (symm : push μ Prod.swap = μ)
    (edges : ∀ z, 0 < μ.mass z → G.Adj z.1 z.2) (N : ℕ) (i : Fin (N+1)) :
    ∃ P : Law (Fin (N+1) → V),
      (∀ x, 0 < P.mass x → ∀ j < i, G.Adj (x j) (x i)) ∧
      (∀ j, push P (fun x => x j) = push μ Prod.fst) ∧
      nats P = i.val * given μ Prod.snd Prod.fst + ((N:ℝ)+1-i.val)*nats (push μ Prod.fst) := by
  let Q := push μ Prod.fst
  have same : push μ Prod.snd = Q := by
    calc
      _ = push (push μ Prod.swap) Prod.fst := (push_comp ..).symm
      _ = _ := by rw [symm]
  have zero (n : ℕ) : ∃ P : Law (Fin (n+1) → V),
      (∀ x, 0 < P.mass x → ∀ j < (0 : Fin (n+1)), G.Adj (x j) (x 0)) ∧
      (∀ j, push P (fun x => x j) = Q) ∧ nats P = ((n:ℝ)+1)*nats Q := by
    obtain ⟨P,m,h⟩ := independent_word Q n
    exact ⟨P,fun _ _ _ hj => (Fin.not_lt_zero _ hj).elim,m,h⟩
  induction N with
  | zero =>
    have e : i = 0 := Fin.ext (by omega)
    subst i
    simpa [Q] using zero 0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simpa [Q] using zero (n+1)
    | succ i =>
      obtain ⟨P,star,marg,ent⟩ := ih i
      obtain ⟨R,old,edge,step⟩ := Tents.glue P (fun x => x i) μ (marg i)
      have newMargin : push R Prod.snd = Q := by
        calc
          _ = push (push R (fun z => (z.1 i,z.2))) Prod.snd := (push_comp ..).symm
          _ = Q := by rw [edge,same]
      refine ⟨push R prepend,?_,?_,?_⟩
      · intro x pos j hj
        obtain ⟨z,rfl,hz⟩ := (push_mass_pos_iff R prepend _).mp pos
        cases j using Fin.cases with
        | zero =>
          have h := push_mass_pos_of R (fun z => (z.1 i,z.2)) hz
          rw [edge] at h
          exact (edges _ h).symm
        | succ j =>
          have h := push_mass_pos_of R Prod.fst hz
          rw [old] at h
          exact star _ h j (Fin.succ_lt_succ_iff.mp hj)
      · intro j
        exact Fin.cases ((first_law R).trans newMargin)
          (fun l => (tail_law R l).trans (by rw [old]; exact marg l)) j
      · have jointId : nats (push μ (fun z => (z.1,z.2))) = nats μ :=
          nats_push_inj μ _ (fun _ _ h => h)
        rw [nats_push_inj R _ (prepend_injective _),step,marg,ent]
        simp only [given,jointId,Fin.val_succ,Nat.cast_succ]
        ring

end
end EntropyTuran
