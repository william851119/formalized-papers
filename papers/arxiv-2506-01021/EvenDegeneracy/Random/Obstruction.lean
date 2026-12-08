import EvenDegeneracy.Random.Stars

namespace EvenDegeneracy.Random.Obstruction
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
private theorem core_neighbors {G : SimpleGraph V} (C S : Finset V) (sub : C⊆S)
    (closed : ∀ x∈C,∀y,G.Adj x y → y∈C) (x : V) (hx : x∈C) :
    neighborCount G S x=neighborCount G C x := by
  unfold neighborCount
  congr 1
  ext y
  simp only [mem_filter]
  exact ⟨fun h=>⟨closed x hx y h.2,h.2⟩,fun h=>⟨sub h.1,h.2⟩⟩

/-- No vertex of a closed odd-degree core can be the first one removed from it. -/
theorem odd_core {G : SimpleGraph V} (C : Finset V) (large : 2<C.card)
    (closed : ∀ x∈C,∀y,G.Adj x y → y∈C) (odd : ∀x∈C,Odd (neighborCount G C x)) :
    ¬EvenDegenerate G := by
  have stays {S T} (h : Eliminates G S T) (sub : C⊆S) : C⊆T := by
    induction h with
    | refl => exact sub
    | step x hx even _ ih =>
      have outside : x∉C := fun h=> (Nat.not_even_iff_odd.mpr (odd x h)) (core_neighbors C _ sub closed x h ▸ even)
      exact ih (fun y hy=>mem_erase.mpr ⟨fun eq=>outside (eq ▸ hy),sub hy⟩)
  rintro ⟨T,small,elim⟩
  exact (not_lt_of_ge ((card_le_card (stays elim (subset_univ _))).trans small)) large

/-- Preserve the sampled edges of the core away from a. Complete its star to give every other
core vertex odd degree, and isolate all vertices off the core. -/
def complete (C : Finset V) (a : V) (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x∈C ∧ y∈C ∧
    (if x=a then y≠a ∧ Even (neighborCount G (C.erase a) y)
     else if y=a then Even (neighborCount G (C.erase a) x) else G.Adj x y)
  symm.symm x y h := by
    obtain ⟨cx,cy,h⟩ := h
    refine ⟨cy,cx,?_⟩
    by_cases hx : x=a <;> by_cases hy : y=a <;> simp_all [SimpleGraph.adj_comm]
  loopless.irrefl x := by
    by_cases h:x=a <;> simp [h]

omit [Fintype V] in
theorem complete_closed (C : Finset V) (a : V) (G : SimpleGraph V) :
    ∀x∈C,∀y,(complete C a G).Adj x y → y∈C := fun _ _ _ h=>h.2.1

omit [Fintype V] in
theorem complete_odd_away (C : Finset V) (a : V) (ha : a∈C) (G : SimpleGraph V)
    (x : V) (hx : x∈C) (ne : x≠a) : Odd (neighborCount (complete C a G) C x) := by
  let D := (C.erase a).filter (G.Adj x)
  have outside : a∉D := fun h=>(mem_erase.mp (mem_filter.mp h).1).1 rfl
  have sets : C.filter ((complete C a G).Adj x)=if Even D.card then insert a D else D := by
    ext y
    by_cases par : Even D.card <;> simp only [par,if_true,if_false]
    all_goals
      by_cases eq : y=a
      · subst y
        simpa only [mem_filter,complete,hx,ha,ne,if_false,if_true,true_and,neighborCount,
          mem_insert_self,D,mem_erase,ne_eq,not_true_eq_false,false_and,iff_true,iff_false] using par
      · simp [D,complete,ne,eq,hx]
  unfold neighborCount
  rw [sets]
  split
  · rename_i par
    rw [card_insert_of_notMem outside]
    obtain ⟨d,hd⟩ := par
    exact ⟨d,by omega⟩
  · rename_i par
    exact Nat.not_even_iff_odd.mp par

theorem complete_obstruction (C : Finset V) (a : V) (ha : a∈C) (G : SimpleGraph V)
    (large : 2<C.card) (even : Even C.card) : ¬EvenDegenerate (complete C a G) := by
  let H := complete C a G
  have closed := complete_closed C a G
  have deg (x : V) : H.degree x=neighborCount H univ x := by simp [degree,neighborFinset_eq_filter,neighborCount]
  have agree (x : V) (hx : x∈C) : H.degree x=neighborCount H C x :=
    (deg x).trans (core_neighbors C univ (subset_univ _) closed x hx)
  apply odd_core C large closed
  intro x hx
  by_cases ne : x=a
  · subst x
    by_contra bad
    have eq : (univ.filter (fun v=>Odd (H.degree v)))=C.erase a := by
      ext v
      by_cases cv : v∈C
      · rw [mem_filter_univ,agree v cv,mem_erase]
        by_cases va : v=a
        · subst v; simp only [ne_eq,not_true_eq_false,false_and,iff_false]; exact bad
        · simp [cv,va,complete_odd_away C a ha G v cv va,H]
      · have zero : neighborCount H univ v=0 := by simp [neighborCount,H,complete,cv]
        simp [cv,deg,zero]
    have parity := H.even_card_odd_degree_vertices
    rw [eq,card_erase_of_mem ha] at parity
    rw [Nat.even_iff] at even parity
    omega
  · exact complete_odd_away C a ha G x hx ne

end
end EvenDegeneracy.Random.Obstruction
