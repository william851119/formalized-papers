import BoxDichotomy.AppendixBlocks
import BoxDichotomy.RestrictedGeometry
namespace BoxDichotomy.Intervals
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def incidences (R : X→Y→Prop) := ∑ x : X,(univ.filter (R x)).card

theorem transpose_count (R : X→Y→Prop) : incidences R=incidences (fun y x=>R x y) := by
  simp only [incidences,card_filter]; rw [sum_comm]

omit [Fintype X] [Fintype Y] in
theorem avoids_relabel (R : X→Y→Prop) {Z : Type*} (e : Z↪X) {s t : ℕ} (avoid : Avoids R s t) :
    Avoids (fun z y=>R (e z) y) s t := by
  rintro ⟨S,T,cs,ct,all⟩
  apply avoid
  refine ⟨S.map e,T,by simpa using cs,ct,?_⟩
  intro x hx; obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  exact all z hz

theorem incidences_sorted {m s t : ℕ} (R : Fin m→Y→Prop) (hs : 0<s) (ht : 0<t)
    (conv : ∀y (a b c : Fin m),R a y→R c y→a≤b→b≤c→R b y) (avoid : Avoids R s t) :
    incidences R≤m*(t-1)+Fintype.card Y*(2*s) := by
  classical
  let inside := middle R s
  let ends (i : Fin m) (y : Y) := R i y ∧ ¬inside i y
  have split : incidences R ≤ incidences inside+incidences ends := by
    rw [incidences,incidences,incidences,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro y e
    have adj := (mem_filter.mp e).2
    simp only [mem_union,mem_filter,mem_univ,true_and]
    by_cases h : inside i y
    · exact Or.inl h
    · exact Or.inr ⟨adj,h⟩
  apply split.trans
  apply Nat.add_le_add
  · calc _ ≤ ∑ _:Fin m,(t-1) := sum_le_sum fun i _=>middle_degree R hs ht conv avoid i
         _ = _ := by simp
  · rw [transpose_count]
    unfold incidences
    calc _ ≤ ∑ _:Y,(2*s) := sum_le_sum fun y _=>by
           apply le_trans _ (boundary_degree R hs y)
           apply card_le_card
           intro i h
           simp only [mem_filter,mem_univ,true_and] at h ⊢
           exact h
         _ = _ := by simp

/-- A labelled point lies in a closed segment, with repeated coordinates allowed. -/
def pointHit (a : X→ℝ) (lo hi : Y→ℝ) (x : X) (y : Y) := lo y≤a x ∧ a x≤hi y

theorem point_degree (a : X→ℝ) (lo hi : Y→ℝ) {s t : ℕ} (hs : 0<s) (ht : 0<t)
    (free : Avoids (pointHit a lo hi) s t) :
    incidences (pointHit a lo hi) ≤ Fintype.card X*(t-1)+Fintype.card Y*(2*s) := by
  let f := (Fintype.equivFin X).symm
  let e := (Tuple.sort (a ∘ f)).trans f
  let R (i : Fin (Fintype.card X)) (y : Y) := pointHit a lo hi (e i) y
  have sorted : Monotone (fun i=>a (e i)) := Tuple.monotone_sort (a ∘ f)
  have conv (y) (u v w : Fin (Fintype.card X)) (l : R u y) (r : R w y) (uv : u≤v) (vw : v≤w) :
      R v y := ⟨l.1.trans (sorted uv),(sorted vw).trans r.2⟩
  have same : incidences (pointHit a lo hi)=incidences R :=
    (e.sum_comp (fun x=>(univ.filter (pointHit a lo hi x)).card)).symm
  exact same.trans_le (incidences_sorted R hs ht conv (avoids_relabel _ e.toEmbedding free))

/-- Proposition A.1. The two end blocks of each segment account for its
partly covered blocks; an interior block can be covered by at most t−1 segments. -/
theorem propositionA_1 (a : X→ℝ) (lo hi : Y→ℝ) {s t : ℕ} (hs : 0<s) (ht : 0<t)
    (nonempty : 0<Fintype.card X+Fintype.card Y) (free : Avoids (pointHit a lo hi) s t) :
    incidences (pointHit a lo hi)<Fintype.card X*t+3*Fintype.card Y*s := by
  apply (point_degree a lo hi hs ht free).trans_lt
  have nxt : t=t-1+1 := by omega
  have pos : 0<Fintype.card X+Fintype.card Y*s := by
    rcases Nat.eq_zero_or_pos (Fintype.card Y) with z|p
    · simp [z] at nonempty ⊢; exact nonempty
    · exact Nat.add_pos_right _ (Nat.mul_pos p hs)
  nlinarith [show Fintype.card X*t=Fintype.card X*(t-1)+Fintype.card X from
    calc _ = Fintype.card X*((t-1)+1) := congrArg (Fintype.card X*·) nxt
         _ = _ := by rw [Nat.mul_add,Nat.mul_one]]
end
end BoxDichotomy.Intervals
