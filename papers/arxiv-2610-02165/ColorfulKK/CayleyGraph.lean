import ColorfulKK.CayleyCounts

namespace ColorfulKK.Cayley
open Finset
open scoped Classical
noncomputable section

abbrev Space (k : ℕ) := Fin k → ZMod 2

theorem space_card (k : ℕ) : Fintype.card (Space k) = 2^k := by
  simp [Space,ZMod.card]

private theorem two (k : ℕ) (x : Space k) : x+x=0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

private def palette (k : ℕ) : ↥(univ.erase (0 : Space k)) ≃ Fin (2^k-1) :=
  Fintype.equivFinOfCardEq (by simp)

private theorem sum_ne_zero {k : ℕ} {x y : Space k} (ne : x ≠ y) : x+y ≠ 0 := by
  intro e
  exact ne (add_right_cancel (e.trans (two k y).symm))

def graph (k : ℕ) : Graph (Space k) (2^k-1) where
  color x y := if h : x=y then none else some (palette k ⟨x+y,mem_erase.mpr
    ⟨sum_ne_zero h,mem_univ _⟩⟩)
  symm x y := by
    by_cases eq : x=y
    · subst y; rfl
    · simp [eq,Ne.symm eq,add_comm x y]
  loopless _ := by simp

private def edgeColor {k : ℕ} (E : Finset (Space k)) : Option (Fin (2^k-1)) :=
  if h : shade E = 0 then none else some (palette k ⟨shade E,mem_erase.mpr ⟨h,mem_univ _⟩⟩)

theorem edgeColor_pair {k : ℕ} {x y : Space k} (ne : x ≠ y) :
    edgeColor {x,y} = (graph k).color x y := by
  simp [graph,edgeColor,shade,sum_pair ne,ne,sum_ne_zero ne]

theorem rainbow_colors (k : ℕ) (S : Finset (Space k)) :
    Rainbow S ↔ Set.InjOn (edgeColor (k:=k)) (S.powersetCard 2) := by
  have pos {E : Finset (Space k)} (h : E ∈ S.powersetCard 2) : shade E ≠ 0 := by
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp h).2
    rw [shade,sum_pair ab]; exact sum_ne_zero ab
  constructor
  · intro h E he F hf eq
    simp only [edgeColor,dif_neg (pos he),dif_neg (pos hf),Option.some.injEq,Equiv.apply_eq_iff_eq,
      Subtype.mk.injEq] at eq
    exact h he hf eq
  · intro h E he F hf eq
    apply h he hf
    simp [edgeColor,pos hf,eq]

/-- Section 7.4. The Cayley coloring has these ordered rainbow clique
counts. Vertices number 2^k and ordered edges number 2^k(2^k−1). -/
theorem rainbow_counts (k : ℕ) :
    let n := 2^k
    2 * (cliques (Space k) 2).card = n*(n-1) ∧
    24 * (cliques (Space k) 4).card = n*(n-1)*(n-2)*(n-4) ∧
    720 * (cliques (Space k) 6).card = n*(n-1)*(n-2)*(n-4)*(n-8)*(n-15) := by
  have h (d : ℕ) (hd : d ≤ 6) := ordered_count (two k) d hd
  refine ⟨?_,?_,?_⟩
  · simpa [prod_range_succ,Nat.factorial,Nat.choose,space_card] using h 2 (by decide)
  · simpa [prod_range_succ,Nat.factorial,Nat.choose,space_card] using h 4 (by decide)
  · simpa [prod_range_succ,Nat.factorial,Nat.choose,space_card] using h 6 (by decide)

end
end ColorfulKK.Cayley
