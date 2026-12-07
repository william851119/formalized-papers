import CliquePowers.RatioShape
import CliquePowers.Neighborhood

namespace CliquePowers

open Set Finset
noncomputable section

@[simp] theorem realChoose_one (x : ℝ) : realChoose x 1 = x := by
  simp [realChoose,falling]

theorem hyperRatio_graph (t : ℕ) (p : ℝ) : hyperRatio t 2 1 p = graphRatio t p := by
  ext x
  simp [hyperRatio,graphRatio]

/-- Proposition 9, the real optimizer and its strict monotonicity intervals. -/
theorem proposition9 {t : ℕ} {p : ℝ} (ht : 3 ≤ t) (hp : (t:ℝ)-1 < p) :
    ∃ s, Peak (graphRatio t p) ((t:ℝ)-1) s := by
  have h : ((t-1:ℕ):ℝ) / ((2-1:ℕ):ℝ) < p := by
    rw [Nat.cast_sub (by omega : 1≤t)]
    simpa using hp
  simpa only [hyperRatio_graph] using hyperRatio_peak (j:=1) (r:=2) (by decide) (by omega : 2<t) h

theorem Peak.le_peak {f : ℝ → ℝ} {l s x : ℝ} (h : Peak f l s) (hx : l < x) : f x ≤ f s := by
  rcases le_total x s with hle|hle
  · exact h.increasing.monotoneOn ⟨hx,hle⟩ ⟨h.interior,le_rfl⟩ hle
  · exact h.decreasing.antitoneOn self_mem_Ici hle hle

def NatMaximum (f : ℝ → ℝ) (t u : ℕ) : Prop :=
  t ≤ u ∧ ∀ a : ℕ, t ≤ a → f a ≤ f u

/-- The integer maximum is attained, and all maximizers lie among two consecutive integers. -/
theorem Peak.integer_max {f : ℝ → ℝ} {t : ℕ} {s : ℝ} (h : Peak f ((t:ℝ)-1) s) (ht : 0<t) :
    ∃ u : ℕ, NatMaximum f t u ∧ ∀ v, NatMaximum f t v →
      v=max t ⌊s⌋₊ ∨ v=max t ⌊s⌋₊ + 1 := by
  let a := max t ⌊s⌋₊
  have ha : t≤a := le_max_left _ _
  have four : s < (a:ℝ)+1 := by
    have hfloor : ((⌊s⌋₊ : ℕ):ℝ) ≤ a := by exact_mod_cast le_max_right t ⌊s⌋₊
    linarith [Nat.lt_floor_add_one s]
  have hs0 : 0≤s := by
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    linarith [h.interior]
  let u := if f a < f (a+1 : ℕ) then a+1 else a
  have hu : t≤u := by dsimp [u]; split <;> omega
  have hu1 : f a ≤ f u := by dsimp [u]; split <;> order
  have hu2 : f (a+1 : ℕ) ≤ f u := by dsimp [u]; split <;> order
  have bound (v : ℕ) (hv : t≤v) (hne : v≠a) (hne' : v≠a+1) : f v < f u := by
    rcases lt_or_gt_of_ne hne with hv'|hv'
    · have hal : a=⌊s⌋₊ := by dsimp [a] at *; omega
      have hle : (a:ℝ)≤s := hal ▸ Nat.floor_le hs0
      have hlt : (v:ℝ) < a := by exact_mod_cast hv'
      have hv₀ : (t:ℝ)-1<v := by
        have : (t:ℝ)≤v := by exact_mod_cast hv
        linarith
      exact (h.increasing ⟨hv₀,hlt.le.trans hle⟩ ⟨hv₀.trans hlt,hle⟩ hlt).trans_le hu1
    · have hlt : ((a+1 : ℕ):ℝ) < v := by exact_mod_cast (show a+1<v by omega)
      have hsle : s ≤ (a+1 : ℕ) := by exact_mod_cast four.le
      exact (h.decreasing hsle (hsle.trans hlt.le) hlt).trans_le hu2
  refine ⟨u,⟨hu,fun v hv => ?_⟩,?_⟩
  · by_cases he : v=a
    · exact he ▸ hu1
    by_cases he' : v=a+1
    · exact he' ▸ hu2
    exact (bound v hv he he').le
  · intro v hv
    by_contra! bad
    exact (bound v hv.1 bad.1 bad.2).not_ge (hv.2 u hu)

theorem theorem3ii {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t u : ℕ} {p C : ℝ} (ht : 3≤t) (hp : (t:ℝ)-1<p)
    (hu : NatMaximum (graphRatio t p) t u) (hG : degreeNorm G p ≤ C) :
    (cliqueCount G t : ℝ) ≤ C^p / ((u:ℝ)*((u:ℝ)-1)^p) * realChoose u t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  have hpos : 0<p := by
    have hk : (3:ℝ)≤(k+1:ℕ) := by exact_mod_cast ht
    linarith
  have hh := neighborhood_ratio_bound G (by omega : 0<k) hu.1 hu.2
  have hr : 0 ≤ graphRatio (k+1) p u := by
    have hu' : (1:ℝ) ≤ u := by exact_mod_cast (le_trans (by omega : 1≤k+1) hu.1)
    rw [graphRatio,realChoose_natCast]; positivity
  refine hh.trans ((mul_le_mul_of_nonneg_left (degreePower_le_of_norm G hpos hG) hr).trans_eq ?_)
  unfold graphRatio
  ring

end
end CliquePowers
