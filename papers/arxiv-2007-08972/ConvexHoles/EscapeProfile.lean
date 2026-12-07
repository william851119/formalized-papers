import ConvexHoles.EscapePlaces

namespace ConvexHoles.Tower.PlaceModel
open Finset WithZero
open scoped Classical WithZero CharTwo
noncomputable section
variable {P : ℕ → Type*} {T : QuadraticPlaceTree P} (M : PlaceModel T)

theorem escape_zero {n j} {p : P n} (h : M.Escaped n j p) :
    M.v n p ((pathAt n).val.x j)<1 := by
  let v := M.v n p
  let X := (pathAt n).val
  have nz (i : ℕ) (hi : i≤n) : v (X.x i)≠0 := v.ne_zero_iff.mpr (X.nonzero i hi)
  have neg : log (v (X.x 0))<0 := by simpa using (log_lt_log (nz 0 (Nat.zero_le _)) one_ne_zero).mpr h.2.1
  apply (log_lt_log (nz j h.1.le) one_ne_zero).mp
  rw [log_one,zero_path_orders X v h.1.le h.2.2.1]
  exact mul_neg_of_pos_of_neg (by positivity) neg

theorem escape_shift {n j} {p : P n} (h : M.Escaped n j p) (early : n<2*j+1) :
    ∃c : (level n).carrier, M.v n p ((level n).x^3-(c^2+c))≤1 := by
  let r := n-(j+1)
  have hj := h.1
  have depth : j+1+r=n := by dsimp [r]; omega
  have phase : r<j := by dsimp [r]; omega
  obtain ⟨_,_,part⟩ := escape_principal_parts (pathAt n).val (M.v n p) hj (M.escape_zero h)
    h.2.2.1 h.2.2.2 phase.le depth.le
  exact ⟨_,by simpa only [depth,(pathAt n).property] using part phase⟩

theorem simple_above {n : ℕ} (q : P (n+1))
    (simple : M.v n (T.parent n q) (level n).x=exp (1:ℤ)) :
    T.ramification n q=2 ∧ M.v (n+1) q (level (n+1)).x=exp (1:ℤ) := by
  obtain ⟨e,next,_⟩ := tower_simple_pole (M.v (n+1) q) (level n).next_equation
    (M.positive n q).1 (M.positive n q).2.1
    (show M.v (n+1) q ((level n).nextBase (level n).x)=exp (T.ramification n q:ℤ) by
      rw [M.restrict,simple,←exp_nsmul]; simp)
  exact ⟨e,next⟩

theorem transition_simple {n j} {p : P n} (h : M.Escaped n j p) (threshold : n=2*j+1)
    (base : M.v n p ((pathAt n).val.x 0)=exp (-1:ℤ)) :
    M.v n p (level n).x=exp (1:ℤ) := by
  have eq : j+1+j=n := by omega
  simpa only [eq,(pathAt n).property] using escape_becomes_simple (pathAt n).val (M.v n p)
    (j:=j) eq.le base (M.escape_zero h) h.2.2.1 h.2.2.2

/-- Until the transition the first coordinate keeps its normalized
order. Starting at the transition the current tower generator is a
simple pole in every extension of the escaping place. -/
theorem escape_profile (n j : ℕ) (p : P n) (h : M.Escaped n j p) :
    (n≤2*j+1 → M.v n p ((pathAt n).val.x 0)=exp (-1:ℤ)) ∧
    (2*j+1≤n → M.v n p (level n).x=exp (1:ℤ)) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j h.1)
  | succ n ih =>
    by_cases eq : j=n
    · subst j
      obtain rfl := (M.escaped_fresh n p).mp h
      have mem := (T.mem_fiber ..).mpr (M.escapeParent n)
      have base : M.v (n+1) (M.escape n) ((pathAt (n+1)).val.x 0)=exp (-1:ℤ) := by
        rw [pathAt_next_old (Nat.zero_le n),M.restrict,M.escapeParent,M.zero_base_order,
          ((M.zero_children n).2 _ mem).1,pow_one]
      exact ⟨fun _ => base,fun low => M.transition_simple h (by omega) base⟩
    · have prior : j<n := by have := h.1; omega
      have old := (M.escaped_old prior p).mp h
      obtain ⟨base,simple⟩ := ih (T.parent n p) old
      by_cases early : n<2*j+1
      · obtain ⟨c,hc⟩ := M.escape_shift old early
        have next : M.v (n+1) p ((pathAt (n+1)).val.x 0)=exp (-1:ℤ) := by
          rw [pathAt_next_old (Nat.zero_le n),M.restrict,M.integralIndex n p c hc,pow_one,base early.le]
        exact ⟨fun _ => next,fun high => M.transition_simple h (by omega) next⟩
      · exact ⟨fun low => False.elim (by omega),fun _ => (M.simple_above p (simple (by omega))).2⟩

theorem escaped_index {n j : ℕ} {p : P n} (h : M.Escaped n j p) (q : P (n+1)) (hq : T.parent n q=p) :
    T.ramification n q=if n<2*j+1 then 1 else 2 := by
  subst p
  split_ifs with early
  · obtain ⟨c,hc⟩ := M.escape_shift h early
    exact M.integralIndex n q c hc
  · exact (M.simple_above q ((M.escape_profile n j (T.parent n q) h).2 (by omega))).1

theorem infinity_children (n : ℕ) (q : P (n+1)) : T.parent n q=M.infinity n ↔ q=M.infinity (n+1) := by
  constructor
  · intro parent
    by_contra ne
    have mem := (T.mem_fiber ..).mpr parent
    have other := (T.mem_fiber ..).mpr (M.infinityParent n)
    have eqn := (T.two_children_exhaust n _ mem other ne (fun a _ => ⟨(M.positive n a).1,(M.positive n a).2.2⟩)).2 q mem
    have normal : M.v n (T.parent n q) (level n).x=exp (1:ℤ) := by
      rw [parent,M.infinityVal,(level n).simple]
    have two := (M.simple_above q normal).1
    omega
  · rintro rfl
    exact M.infinityParent n

theorem infinity_origin (n : ℕ) (p : P n) : 1<M.v n p ((pathAt n).val.x 0) ↔ p=M.infinity n := by
  induction n with
  | zero => simpa [(pathAt 0).property] using M.baseInfinity p
  | succ n ih => rw [pathAt_next_old (Nat.zero_le n),M.large_lift,ih,M.infinity_children]

/-- Every genuine pole comes from the chosen infinity place or from
a uniquely determined first escape above zero. -/
theorem pole_classes {n} (p : P n) (pole : 1<M.v n p (level n).x) :
    p=M.infinity n ∨ ∃!j,M.Escaped n j p := by
  have atEnd : 1<M.v n p ((pathAt n).val.x n) := by rwa [(pathAt n).property]
  rcases pole_origin (pathAt n).val (M.v n p) atEnd with inf|⟨j,hj,uni⟩
  · exact Or.inl ((M.infinity_origin n p).mp inf)
  · have small : M.v n p ((pathAt n).val.x 0)<1 := by
      by_contra! large
      rcases eq_or_lt_of_le large with eq|gt
      · have unit := unit_trajectory (pathAt n).val (M.v n p) eq.symm n le_rfl
        exact atEnd.ne' unit
      · have largej := pole_trajectory (pathAt n).val (M.v n p) gt j (by simpa using hj.1.le)
        exact (by simpa using largej : 1<M.v n p ((pathAt n).val.x j)).not_gt hj.2.1
    exact Or.inr ⟨j,⟨hj.1,small,hj.2.2.2,hj.2.2.1⟩,fun k hk =>
      uni k ⟨hk.1,M.escape_zero hk,hk.2.2.2,hk.2.2.1⟩⟩

end
end ConvexHoles.Tower.PlaceModel
