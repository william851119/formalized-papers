import EvenDegeneracy.Random.GraphLaw

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem graphLaw_positive {p : ℝ} (hp : 0<p) (hq : p<1) (G : SimpleGraph V) :
    0<(graphLaw V p hp.le hq.le).mass G := by
  rw [graphLaw_mass]
  exact prod_pos (fun i _=>by unfold bitMass; split <;> first | exact sub_pos.mpr hq | exact hp)

theorem mass_le_prob {X : Type*} [Fintype X] (P : Law X) (E : X→Prop) {x : X} (hx : E x) :
    P.mass x≤prob P E := by
  unfold prob
  calc
    _ = (if E x then P.mass x else 0) := (if_pos hx).symm
    _ ≤ _ := single_le_sum (f:=fun a=>if E a then P.mass a else 0)
      (fun a _=>by split <;> first | exact P.nonneg _ | exact le_rfl) (mem_univ _)

theorem prob_compl {X : Type*} [Fintype X] (P : Law X) (E : X→Prop) :
    prob P (fun x=>¬E x) = 1-prob P E := by
  rw [eq_sub_iff_add_eq]
  simp only [prob,←sum_add_distrib,←P.total]
  exact sum_congr rfl (fun x _=>by by_cases h:E x <;> simp [h])

def failureAt (p : ℝ) (hp : 0≤p) (hq : p≤1) (A : Finset V) (G : SimpleGraph V) : ℝ :=
  if h : 0<prob (graphLaw V p hp hq) (fun H=>revealed A H=revealed A G) then
    prob (partiallyRevealed p hp hq A (revealed A G) h) (fun H=>¬EvenDegenerate H)
  else 0

theorem failureAt_eq {p : ℝ} (hp : 0≤p) (hq : p≤1) (A : Finset V) (G : SimpleGraph V)
    (h : 0<prob (graphLaw V p hp hq) (fun H=>revealed A H=revealed A G)) :
    failureAt p hp hq A G=prob (partiallyRevealed p hp hq A (revealed A G) h) (fun H=>¬EvenDegenerate H) := by
  simp [failureAt,h]

def failureValues (α p : ℝ) (hp : 0≤p) (hq : p≤1) (n : ℕ) : Finset ℝ :=
  insert 0 (((univ : Finset (Finset (Fin n) × SimpleGraph (Fin n))).filter
    (fun z=>(z.1.card:ℝ)≤(n:ℝ)^(1-2*α))).image (fun z=>failureAt p hp hq z.1 z.2))

/-- Definition 2.2. Each feasible observation has a reference graph realizing it. -/
def failure (α p : ℝ) (hp : 0≤p) (hq : p≤1) (n : ℕ) : ℝ :=
  (failureValues α p hp hq n).max' (insert_nonempty ..)

theorem failureAt_le {p α : ℝ} (hp : 0≤p) (hq : p≤1) {n : ℕ} (A : Finset (Fin n))
    (admissible : (A.card:ℝ)≤(n:ℝ)^(1-2*α)) (G : SimpleGraph (Fin n)) :
    failureAt p hp hq A G≤failure α p hp hq n := by
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨(A,G),mem_filter.mpr ⟨mem_univ _,admissible⟩,rfl⟩)

theorem failure_lt_of_completion (α : ℝ) {p : ℝ} (hp : 0<p) (hq : p<1) (n : ℕ)
    (fill : ∀ A : Finset (Fin n), (A.card:ℝ)≤(n:ℝ)^(1-2*α) → ∀ G : SimpleGraph (Fin n),
      ∃ H : SimpleGraph (Fin n), revealed A H= revealed A G ∧ EvenDegenerate H) :
    failure α p hp.le hq.le n < 1 := by
  have h := max'_mem (failureValues α p hp.le hq.le n) (insert_nonempty ..)
  change failure α p hp.le hq.le n ∈ insert 0 _ at h
  rcases mem_insert.mp h with zero|entry
  · rw [zero]; norm_num
  · obtain ⟨⟨A,G⟩,mem,eq⟩ := mem_image.mp entry
    obtain ⟨H,obs,good⟩ := fill A (mem_filter.mp mem).2 G
    rw [←eq]
    unfold failureAt
    split
    · rename_i pos
      rw [prob_compl,sub_lt_self_iff]
      apply lt_of_lt_of_le _ (mass_le_prob _ _ good)
      simp only [partiallyRevealed,condition,obs,if_true]
      exact div_pos (graphLaw_positive hp hq H) pos
    · norm_num

end
end EvenDegeneracy.Random
