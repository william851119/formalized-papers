import EvenDegeneracy.Stars.Observations

namespace EvenDegeneracy.Stars
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem bit_double (b : Bit) : b+b=0 := by rcases bit_cases b with rfl|rfl <;> rfl

omit [Fintype V] in
theorem parity_union (X : Pair V→Bit) {S T : Finset (Pair V)} (disj : Disjoint S T) :
    parity X (S∪T)=parity X S+parity X T := sum_union disj

private theorem star_weight (S T : Finset V) (e : Pair V) (b : Bit) :
    (∑v∈S,if e∈star v T then b else 0) =
    (if lo e∈S ∧ hi e∈T then b else 0)+(if hi e∈S ∧ lo e∈T then b else 0) := by
  have diff := (endpoints_lt e).ne
  have split (v : V) : (if e∈star v T then b else 0) =
      (if lo e=v ∧ hi e∈T then b else 0)+(if hi e=v ∧ lo e∈T then b else 0) := by
    by_cases a : lo e=v <;> by_cases c : hi e=v <;> by_cases d : lo e∈T <;>
      by_cases f : hi e∈T <;> simp_all [star]
  simp_rw [split]
  rw [sum_add_distrib]
  by_cases a : hi e∈T <;> by_cases c : lo e∈T <;> simp [a,c]

theorem star_sum (X : Pair V→Bit) (S T : Finset V) :
    (∑v∈S,parity X (star v T)) = ∑e,
      ((if lo e∈S ∧ hi e∈T then X e else 0)+(if hi e∈S ∧ lo e∈T then X e else 0)) := by
  have expand (v : V) : parity X (star v T)=∑e,if e∈star v T then X e else 0 := by
    rw [sum_ite_mem]; simp [parity]
  simp_rw [expand]
  rw [sum_comm]
  exact sum_congr rfl (fun e _ => star_weight S T e (X e))

theorem star_sum_disjoint (X : Pair V→Bit) {S T : Finset V} (disj : Disjoint S T) :
    (∑v∈S,parity X (star v T)) = parity X (cross S T) := by
  rw [star_sum]
  simp only [parity,cross,edges,sum_filter]
  apply sum_congr rfl
  intro e _
  have no : lo e∈S → lo e∉T := fun h => disjoint_left.mp disj h
  by_cases a : lo e∈S <;> by_cases b : lo e∈T <;> by_cases c : hi e∈S <;>
    by_cases d : hi e∈T <;> simp_all

theorem cross_comm (S T : Finset V) : cross S T=cross T S := by
  ext e
  simp only [cross,mem_edges]
  tauto

theorem star_sum_kept (X : Pair V→Bit) {S R : Finset V} (sub : S⊆R) :
    (∑v∈S,parity X (star v R)) = parity X (cross S (R\S)) := by
  rw [star_sum]
  simp only [parity,cross,edges,sum_filter]
  apply sum_congr rfl
  intro e _
  have h := @sub (lo e)
  have h' := @sub (hi e)
  by_cases a : lo e∈S <;> by_cases b : lo e∈R <;> by_cases c : hi e∈S <;>
    by_cases d : hi e∈R <;> simp_all [bit_double]

theorem star_union (X : Pair V→Bit) (v : V) {S T : Finset V} (disj : Disjoint S T) :
    parity X (star v (S∪T))=parity X (star v S)+parity X (star v T) := by
  have eq : star v (S∪T)=star v S∪star v T := by ext e; simp [star]; tauto
  rw [eq]
  apply parity_union
  apply disjoint_left.mpr
  intro e
  have ne := (endpoints_lt e).ne
  simp only [star,mem_row]
  grind [disjoint_left.mp disj]

variable {N s : ℕ}
namespace Side
variable (D : Side V s N) (η : ℕ)

theorem disjoint_early_left : Disjoint (D.early η) (D.leftOutside η) :=
  disjoint_left.mpr (fun _ hp ht => (mem_sdiff.mp ht).2 (D.early_front η hp))

theorem disjoint_late_right : Disjoint (D.late η) (D.rightOutside η) :=
  disjoint_left.mpr (fun _ h t => D.late_not_kept h (mem_sdiff.mp t).1)

theorem sum_q₁ (X : Pair V→Bit) : (∑v,D.earlyReduced η X v)=parity X (D.sigma1 η) := by
  exact (sum_coe_sort (D.early η) (fun v=>parity X (star v (D.leftOutside η)))).trans
    (star_sum_disjoint X (D.disjoint_early_left η))

theorem sum_q₂ (X : Pair V→Bit) : (∑v,D.lateReduced η X v)=parity X (D.sigma2 η) := by
  exact (sum_coe_sort (D.late η) (fun v=>parity X (star v (D.rightOutside η)))).trans
    (star_sum_disjoint X (D.disjoint_late_right η))

theorem sum_principal (X : Pair V→Bit) :
    (∑v,D.principalReduced η X v)=parity X (D.unobserved η) := by
  have owner {e : Pair V} (h : e∈D.unobserved η) : lo e∈D.leftOutside η := by
    by_contra no
    have both := mem_inter.mpr ⟨mem_forward.mpr rfl,h⟩
    rw [D.forward_empty η no] at both
    exact notMem_empty _ both
  have roweq (v : V) : parity X (D.pRow η v) =
      ∑e∈D.unobserved η,if lo e=v then X e else 0 := by
    unfold parity pRow
    rw [←sum_filter]
    congr 1
    ext e
    simp only [mem_inter,mem_filter,mem_forward,and_comm]
  apply (sum_coe_sort (D.leftOutside η) (fun v=>parity X (D.pRow η v))).trans
  simp only [roweq]
  rw [sum_comm]
  exact sum_congr rfl (fun e h => by simp [owner h])

/-- Observation 5.19. The total of the two query families equals the cut
parity, also equal to the sum of the known internal degrees at exposed vertices. -/
theorem observation5_19 (X : Pair V→Bit) :
    (∑v,D.rightReduced η X v)+(∑v,D.lateReduced η X v) =
        parity X (cross (D.exposed η) (D.rightOutside η)) ∧
      parity X (cross (D.exposed η) (D.rightOutside η)) =
        ∑v∈D.exposed η,parity X (star v D.kept) := by
  have disj : Disjoint D.kept (D.late η) := disjoint_left.mpr (fun _ k l => D.late_not_kept l k)
  have sub : D.exposed η ⊆ D.kept := inter_subset_left
  have complement : D.kept \ D.rightOutside η = D.exposed η := by
    ext v; simp only [rightOutside,mem_sdiff]; have h := @sub v; tauto
  constructor
  · rw [show (∑v,D.rightReduced η X v)=∑v∈D.rightOutside η,parity X (star v (D.kept∪D.late η))
        from sum_coe_sort _ (fun v=>parity X (star v (D.kept∪D.late η)))]
    simp only [star_union X _ disj,sum_add_distrib,D.sum_q₂]
    rw [star_sum_kept (S:=D.rightOutside η) X (sdiff_subset : D.rightOutside η ⊆ D.kept),complement,
      star_sum_disjoint X (D.disjoint_late_right η).symm]
    rw [cross_comm (D.rightOutside η) (D.exposed η),cross_comm (D.rightOutside η) (D.late η)]
    simp [sigma2,add_assoc,bit_double]
  · exact (star_sum_kept X sub).symm

end Side
end
end EvenDegeneracy.Stars
