import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace KKEntropy.Joints.Balance
open Finset Real
open scoped Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L]

/-- If every nonempty positive upper level set carries weight at least ε,
integrating the level sets bounds every coordinate. -/
theorem level_bound (b : P→ℝ) {ε : ℝ} (ep : 0≤ε) (u : P→ℝ) (nonneg : ∀p,0≤u p)
    (cuts : ∀ t : ℝ,0<t → (∃ p,t≤u p) → ε≤∑p∈univ.filter (fun p => t≤u p),b p)
    (p : P) : ε*u p ≤ ∑ q,b q*u q := by
  classical
  generalize rank : (univ.filter (fun q => 0<u q)).card = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    let T := univ.filter (fun q => 0<u q)
    by_cases ne : T.Nonempty
    · obtain ⟨q,hq,minimum⟩ := T.exists_min_image u ne
      let a := u q
      have ap : 0<a := (mem_filter.mp hq).2
      let y (v : P) := max (u v-a) 0
      have bound (v : P) : 0<u v → a≤u v := fun pos => minimum v (mem_filter.mpr ⟨mem_univ _,pos⟩)
      have smaller : univ.filter (fun v => 0<y v) ⊂ T := by
        apply ssubset_iff_of_subset (fun v hv => ?_) |>.mpr
        · exact ⟨q,hq,by simp [y,a]⟩
        · apply mem_filter.mpr ⟨mem_univ _,?_⟩
          have e := (mem_filter.mp hv).2
          dsimp [y] at e
          grind
      have levels {t : ℝ} (ht : 0<t) (v : P) : t≤y v ↔ t+a≤u v := by dsimp [y]; grind
      have high (t : ℝ) (ht : 0<t) (has : ∃v,t≤y v) :
          ε≤∑v∈univ.filter (fun v => t≤y v),b v := by
        obtain ⟨v,hv⟩ := has
        simpa only [levels ht] using cuts (t+a) (add_pos ht ap) ⟨v,(levels ht v).mp hv⟩
      have dy := ih _ (rank ▸ card_lt_card smaller) y (fun v => le_max_right _ _) high rfl
      have gap := cuts a ap ⟨q,le_rfl⟩
      have decomp (v : P) : b v*u v=b v*y v+(if a≤u v then b v*a else 0) := by
        by_cases h : a≤u v
        · rw [if_pos h,show y v=u v-a from max_eq_left (sub_nonneg.mpr h)]; ring
        · have z : u v=0 := le_antisymm (le_of_not_gt (fun pos => h (bound v pos))) (nonneg v)
          rw [if_neg h,show y v=0 from max_eq_right (by linarith),z]; ring
      simp_rw [decomp,sum_add_distrib,←sum_filter,←sum_mul]
      have first : u p≤y p+a := by dsimp [y]; grind
      exact (mul_le_mul_of_nonneg_left first ep).trans (by rw [mul_add]; exact add_le_add dy (mul_le_mul_of_nonneg_right gap ap.le))
    · have zero (v : P) : u v=0 := le_antisymm (le_of_not_gt (fun pos =>
        ne ⟨v,mem_filter.mpr ⟨mem_univ _,pos⟩⟩)) (nonneg v)
      simp [zero]

/-- Demand m at every point versus the line weights meeting a subset. -/
def touched (N : L→Finset P) (S : Finset P) : Finset L :=
  univ.filter (fun l => ∃p∈S,p∈N l)

theorem uniform_margin [Nonempty P] (N : L→Finset P) (w : L→ℝ) (m : ℝ)
    (strict : ∀ S : Finset P,S.Nonempty → S≠univ → m*S.card<∑l∈touched N S,w l) :
    ∃ ε : ℝ, 0<ε ∧ ∀ S : Finset P,S.Nonempty → S≠univ → m*S.card+ε≤∑l∈touched N S,w l := by
  classical
  let Q := (univ : Finset (Finset P)).filter (fun S => S.Nonempty ∧ S≠univ)
  let margin (S : Finset P) := (∑l∈touched N S,w l)-m*S.card
  let T : Finset ℝ := insert 1 (Q.image margin)
  have ne : T.Nonempty := insert_nonempty ..
  refine ⟨T.min' ne,?_,?_⟩
  · have ht := T.min'_mem ne
    rcases mem_insert.mp ht with eq|h
    · rw [eq]; norm_num
    · obtain ⟨S,hS,he⟩ := mem_image.mp h
      rw [←he]; exact sub_pos.mpr (strict S (mem_filter.mp hS).2.1 (mem_filter.mp hS).2.2)
  · intro S hS hu
    have mem : margin S ∈ T := mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hS,hu⟩))
    exact (le_sub_iff_add_le.mp (T.min'_le _ mem)) |> (fun h => by linarith)

end
end KKEntropy.Joints.Balance
