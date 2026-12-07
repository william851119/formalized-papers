import ConvexHoles.BalancedCut

namespace RedBlue
open ConvexHoles Finset Set
open scoped Classical
noncomputable section

private theorem card_lt_add_ge {ι : Type*} (S : Finset ι) (f : ι → ℝ) (v : ℝ) :
    (S.filter (fun x => f x < v)).card + (S.filter (fun x => v ≤ f x)).card = S.card := by
  simpa only [not_lt] using card_filter_add_card_filter_not (s:=S) (p:=fun x => f x < v)

private theorem card_le_add_gt {ι : Type*} (S : Finset ι) (f : ι → ℝ) (v : ℝ) :
    (S.filter (fun x => f x ≤ v)).card + (S.filter (fun x => v < f x)).card = S.card := by
  simpa only [not_le] using card_filter_add_card_filter_not (s:=S) (p:=fun x => f x ≤ v)

private theorem orderLevel_eq_of_rank {ι : Type*} (S : Finset ι) {r : ℕ} (pos : 0<r)
    (enough : r≤S.card) (f : ι→ℝ) (v : ℝ)
    (below : (S.filter (fun x => f x < v)).card < r)
    (upto : r ≤ (S.filter (fun x => f x ≤ v)).card) : orderLevel S pos enough f = v := by
  obtain ⟨low,high⟩ := orderLevel_rank S pos enough f
  rcases lt_trichotomy (orderLevel S pos enough f) v with h|h|h
  · have sub := monotone_filter_right S (q:=fun x => f x<v)
      (fun x _ (hx : f x ≤ orderLevel S pos enough f) => hx.trans_lt h)
    exact False.elim (below.not_ge (high.trans (card_le_card sub)))
  · exact h
  · have sub := monotone_filter_right S (q:=fun x => f x<orderLevel S pos enough f)
      (fun x _ (hx : f x ≤ v) => hx.trans_lt h)
    exact False.elim (low.not_ge (upto.trans (card_le_card sub)))

private theorem median_neg {ι : Type*} (S : Finset ι) {k : ℕ} (size : S.card=2*k+1)
    (f : ι → ℝ) :
    orderLevel S (Nat.zero_lt_succ k) (by omega) (fun x => -f x) =
    -orderLevel S (Nat.zero_lt_succ k) (by omega) f := by
  let v := orderLevel S (Nat.zero_lt_succ k) (by omega) f
  have rank := orderLevel_rank S (Nat.zero_lt_succ k) (by omega) f
  change (S.filter (fun x => f x < v)).card < k+1 ∧ k+1 ≤ (S.filter (fun x => f x ≤ v)).card at rank
  have ltGe := card_lt_add_ge S f v
  have leGt := card_le_add_gt S f v
  apply orderLevel_eq_of_rank
  · change (S.filter (fun x => -f x < -v)).card < k+1
    simp only [neg_lt_neg_iff]
    omega
  · change k+1 ≤ (S.filter (fun x => -f x ≤ -v)).card
    simp only [neg_le_neg_iff]
    omega

/-- During a half-turn the median signed height about the apex changes sign.
For an odd number of other points a line through the apex meets their median. -/
theorem exists_middle_functional (S : Finset (Space 2)) (a : Space 2) {k : ℕ}
    (size : S.card = 2*k+1) :
    ∃ L : Space 2 →ₗ[ℝ] ℝ, L≠0 ∧
      (S.filter (fun x => L x < L a)).card ≤ k ∧
      (S.filter (fun x => L a < L x)).card ≤ k ∧
      ∃ q∈S, L q=L a := by
  let X := (EuclideanSpace.proj (𝕜:=ℝ) (0 : Fin 2)).toLinearMap
  let Y := (EuclideanSpace.proj (𝕜:=ℝ) (1 : Fin 2)).toLinearMap
  let F (t : ℝ) := t • X + (1-|t|) • Y
  let f (t : ℝ) (x : Space 2) := F t x - F t a
  let mid (t : ℝ) := orderLevel S (Nat.zero_lt_succ k) (by omega) (f t)
  have con : Continuous mid := by
    apply orderLevel_continuous S (Nat.zero_lt_succ k) (by omega) (fun x t => f t x)
    intro x _
    change Continuous (fun t : ℝ => (t*x 0 + (1-|t|)*x 1) - (t*a 0 + (1-|t|)*a 1))
    fun_prop
  have flip : f (-1) = fun x => -f 1 x := by
    funext x
    simp [f,F,neg_sub]
    ring
  have ends : mid (-1) = -mid 1 := by
    dsimp only [mid]
    rw [flip,median_neg S size]
  have root : ∃ t : ℝ, mid t=0 := by
    by_cases s : 0 ≤ mid 1
    · obtain ⟨t,_,h⟩ := intermediate_value_Icc (show (-1:ℝ)≤1 by norm_num) con.continuousOn
        (show 0∈Icc (mid (-1)) (mid 1) from ⟨by linarith,s⟩)
      exact ⟨t,h⟩
    · obtain ⟨t,_,h⟩ := intermediate_value_Icc' (show (-1:ℝ)≤1 by norm_num) con.continuousOn
        (show 0∈Icc (mid 1) (mid (-1)) from ⟨by linarith,by linarith⟩)
      exact ⟨t,h⟩
  obtain ⟨t,zero⟩ := root
  have nz : F t≠0 := by
    intro eq
    have h0 := LinearMap.congr_fun eq (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h1 := LinearMap.congr_fun eq (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    simp [F,X,Y,EuclideanSpace.proj] at h0 h1
    simp [h0] at h1
  have rank := orderLevel_rank S (Nat.zero_lt_succ k) (by omega) (f t)
  change (S.filter (fun x => f t x < mid t)).card < k+1 ∧
    k+1 ≤ (S.filter (fun x => f t x ≤ mid t)).card at rank
  rw [zero] at rank
  have counts := card_le_add_gt S (f t) 0
  obtain ⟨q,hq,eq⟩ := orderLevel_mem S (Nat.zero_lt_succ k) (by omega) (f t)
  change f t q=mid t at eq
  rw [zero] at eq
  simp only [f,sub_lt_zero,sub_nonpos,sub_pos,sub_eq_zero] at rank counts eq
  exact ⟨F t,nz,by omega,by omega,q,hq,eq⟩

end
end RedBlue
