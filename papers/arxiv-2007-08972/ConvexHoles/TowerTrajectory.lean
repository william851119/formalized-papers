import ConvexHoles.TowerOrders

namespace ConvexHoles.Tower
open WithZero
open scoped WithZero CharTwo
noncomputable section

variable {K : Type*} [Field K] [CharP K 2]

/-- All the tower equations through the chosen level, embedded in one
field. The field can be any later field of the tower. -/
structure Trajectory (K : Type*) [Field K] (N : ℕ) where
  x : ℕ → K
  z : ℕ → K
  nonzero : ∀ i,i≤N → x i≠0
  step : ∀ i,i<N → TowerStep (x i) (z i)
  next : ∀ i,i<N → x (i+1)=z i/x i

omit [CharP K 2] in
private theorem root_bounded (v : Valuation K ℤᵐ⁰) {x z : K} (step : TowerStep x z)
    (reg : v x≤1) : v z≤1 := by
  apply artin_root_regular v
  rw [step,map_pow]
  exact pow_le_one₀ zero_le' reg

/-- Away from the zero and polar fibers, every tower right-hand side
is integral at every subsequent level. -/
theorem unit_trajectory {N : ℕ} (T : Trajectory K N) (v : Valuation K ℤᵐ⁰)
    (unit : v (T.x 0)=1) : ∀ i,i≤N → v (T.x i)=1 := by
  intro i
  induction i with
  | zero => exact fun _ => unit
  | succ i ih =>
    intro hi
    have old := ih (by omega)
    have step := T.step i hi
    have reg := root_bounded v step old.le
    have zunit : v (T.z i)=1 := by
      apply reg.antisymm
      by_contra! small
      have a : v ((T.z i)^2)<1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' small (by decide)
      have pole := (v.map_add ((T.z i)^2) (T.z i)).trans_lt (max_lt a small)
      rw [step,map_pow,old,one_pow] at pole
      exact pole.false
    rw [T.next i hi,map_div₀,zunit,old,div_self one_ne_zero]

/-- Above a zero, exactly one of z and z+1 reduces to zero. -/
theorem zero_step_split (v : Valuation K ℤᵐ⁰) {x z : K} (step : TowerStep x z)
    (zero : v x<1) : (v z<1 ∧ v (z+1)=1) ∨ (v z=1 ∧ v (z+1)<1) := by
  have reg := root_bounded v step zero.le
  rcases lt_or_eq_of_le reg with small|unit
  · exact Or.inl ⟨small,by rw [v.map_add_eq_of_lt_right (by simpa using small),map_one]⟩
  · right
    refine ⟨unit,?_⟩
    have eqn : z*(z+1)=x^3 := by rw [←step]; ring
    have val := congrArg v eqn
    rw [map_mul,unit,one_mul,map_pow] at val
    rw [val]
    exact pow_lt_one₀ zero_le' zero (by decide)

omit [CharP K 2] in
private theorem pole_next (v : Valuation K ℤᵐ⁰) {x z : K} (step : TowerStep x z)
    (hp : 1<v x) : 1<v (z/x) := by
  have ord := (tower_pole_order v step hp).2
  have nzx := (zero_lt_one.trans hp).ne'
  have hvx : 0<log (v x) := by simpa using (log_lt_log one_ne_zero nzx).mpr hp
  have nzy : v (z/x)≠0 := by
    rw [map_div₀]
    exact div_ne_zero (zero_lt_one.trans (tower_root_has_pole v step hp)).ne' nzx
  apply (log_lt_log one_ne_zero nzy).mp
  rw [log_one]
  omega

/-- A branch departing the zero path after j zero steps has exactly j
subsequent steps with a removable Artin–Schreier pole. At step r the
shift is the inverse of the actual earlier root z(j−r−1). -/
theorem escape_principal_parts {N : ℕ} (T : Trajectory K N) (v : Valuation K ℤᵐ⁰)
    {j : ℕ} (valid : j<N) (zero : v (T.x j)<1) (earlier : ∀ i,i<j → v (T.z i)<1)
    (escape : v (T.z j+1)<1) {r : ℕ} (phase : r≤j) (depth : j+1+r≤N) :
    1<v (T.x (j+1+r)) ∧ SamePolePart v ((T.x (j+1+r))^3) ((T.x (j-r))⁻¹^3) ∧
      (r<j → v ((T.x (j+1+r))^3-(((T.z (j-r-1))⁻¹)^2+(T.z (j-r-1))⁻¹))≤1) := by
  have rem (r : ℕ) (hr : r<j) (near : SamePolePart v ((T.x (j+1+r))^3) ((T.x (j-r))⁻¹^3)) :
      v ((T.x (j+1+r))^3-(((T.z (j-r-1))⁻¹)^2+(T.z (j-r-1))⁻¹))≤1 := by
    let k := j-r-1
    have klt : k<j := by dsimp [k]; omega
    have id := (tower_step_identities (T.nonzero k (by omega)) (T.step k (by omega))).2.2
    change v (_-_)≤1 at near
    rw [show j-r=k+1 by dsimp [k]; omega,T.next k (by omega),id] at near
    exact near
  suffices h : 1<v (T.x (j+1+r)) ∧ SamePolePart v ((T.x (j+1+r))^3) ((T.x (j-r))⁻¹^3) from
    ⟨h.1,h.2,fun hr => rem r hr h.2⟩
  induction r with
  | zero =>
    have e := tower_escape v (T.nonzero j valid.le) (T.step j valid) escape
    have zunit : v (T.z j)=1 := by
      rcases zero_step_split v (T.step j valid) zero with ⟨_,h⟩|h
      · exact False.elim (escape.ne h)
      · exact h.1
    rw [Nat.add_zero,Nat.sub_zero,T.next j valid]
    exact ⟨by rw [map_div₀,zunit,one_div]; exact one_lt_inv₀ ((v.pos_iff).mpr (T.nonzero _ valid.le)) |>.mpr zero,e⟩
  | succ r ih =>
    obtain ⟨pole,near⟩ := ih (by omega) (by omega)
    let k := j-r-1
    have klt : k<j := by dsimp [k]; omega
    have compare := tower_unramified_shift v pole (T.step (j+1+r) (by omega))
      (T.nonzero k (by omega)) (T.step k (by omega)) (earlier k klt)
    have kplus : j-r=k+1 := by dsimp [k]; omega
    rw [kplus,T.next k (by omega)] at near
    have next := (compare near).2
    rw [show j+1+(r+1)=(j+1+r)+1 by omega,T.next (j+1+r) (by omega)]
    exact ⟨pole_next v (T.step _ (by omega)) pole,by simpa [k,Nat.sub_sub] using next⟩

/-- Orders along the zero path double at every level, measured at any
fixed place of a common overfield. -/
theorem zero_path_orders {N : ℕ} (T : Trajectory K N) (v : Valuation K ℤᵐ⁰)
    {j : ℕ} (depth : j≤N) (earlier : ∀ i,i<j → v (T.z i)<1) :
    log (v (T.x j))=(2:ℤ)^j * log (v (T.x 0)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (tower_zero_orders v (T.nonzero j (by omega)) (T.step j depth)).1
      (earlier j (by omega))
    rw [←T.next j depth,ih (by omega) (fun i hi => earlier i (by omega))] at h
    rw [h,pow_succ]
    ring

omit [CharP K 2] in
/-- Once a pole appears it persists to every higher level. -/
theorem pole_trajectory {N : ℕ} (T : Trajectory K N) (v : Valuation K ℤᵐ⁰)
    {i : ℕ} (pole : 1<v (T.x i)) (r : ℕ) (depth : i+r≤N) : 1<v (T.x (i+r)) := by
  induction r with
  | zero => simpa using pole
  | succ r ih =>
    rw [←Nat.add_assoc,T.next (i+r) (by omega)]
    exact pole_next v (T.step _ (by omega)) (ih (by omega))

/-- After leaving the zero path, pole orders halve at each subsequent
step. Hence exactly at the first potentially ramified step the pole is
simple, when the preceding extensions have index one over x₁=0. -/
theorem escape_orders {N : ℕ} (T : Trajectory K N) (v : Valuation K ℤᵐ⁰)
    {j : ℕ} (valid : j<N) (zero : v (T.x j)<1) (earlier : ∀ i,i<j → v (T.z i)<1)
    (escape : v (T.z j+1)<1) {r : ℕ} (depth : j+1+r≤N) :
    (2:ℤ)^r*log (v (T.x (j+1+r))) = -(2^j*log (v (T.x 0))) := by
  induction r with
  | zero =>
    simp only [pow_zero,one_mul,Nat.add_zero]
    rw [T.next j valid,(tower_zero_orders v (T.nonzero j valid.le) (T.step j valid)).2 escape,
      zero_path_orders T v valid.le earlier]
  | succ r ih =>
    have start := (escape_principal_parts T v valid zero earlier escape (r:=0) (by omega) (by omega)).1
    have pole := pole_trajectory T v start r (by omega : j+1+0+r≤N)
    have h := (tower_pole_order v (T.step (j+1+r) (by omega)) pole).2
    rw [←T.next (j+1+r) (by omega)] at h
    rw [show j+1+(r+1)=(j+1+r)+1 by omega,pow_succ,mul_assoc,h]
    exact ih (by omega)

theorem escape_becomes_simple {N : ℕ} (T : Trajectory K N) (v : Valuation K ℤᵐ⁰)
    {j : ℕ} (depth : j+1+j≤N) (base : v (T.x 0)=exp (-1:ℤ))
    (zero : v (T.x j)<1) (earlier : ∀ i,i<j → v (T.z i)<1)
    (escape : v (T.z j+1)<1) : v (T.x (j+1+j))=exp (1:ℤ) := by
  have eqn := escape_orders T v (by omega) zero earlier escape depth
  rw [base,log_exp] at eqn
  have logone : log (v (T.x (j+1+j)))=1 := by
    apply mul_left_cancel₀ (pow_ne_zero j (by decide : (2:ℤ)≠0))
    simpa using eqn
  rw [← exp_log ((v.ne_zero_iff).mpr (T.nonzero _ depth)),logone]

/-- Every pole at the last level comes from infinity or from a unique
first escape above zero. All earlier roots on an escaping branch vanish. -/
theorem pole_origin {N : ℕ} (T : Trajectory K N) (v : Valuation K ℤᵐ⁰) (pole : 1<v (T.x N)) :
    1<v (T.x 0) ∨ ∃! j : ℕ,j<N ∧ v (T.x j)<1 ∧ v (T.z j+1)<1 ∧
      ∀ i,i<j → v (T.z i)<1 := by
  classical
  rcases lt_trichotomy (v (T.x 0)) 1 with zero|unit|inf
  · right
    have low (j : ℕ) (depth : j≤N) (prior : ∀ i,i<j → v (T.z i)<1) : v (T.x j)<1 := by
      have nz (i : ℕ) (hi : i≤N) : v (T.x i)≠0 := (v.ne_zero_iff).mpr (T.nonzero i hi)
      have neg : log (v (T.x 0))<0 := by simpa using (log_lt_log (nz _ (by omega)) one_ne_zero).mpr zero
      apply (log_lt_log (nz _ depth) one_ne_zero).mp
      rw [log_one,zero_path_orders T v depth prior]
      exact mul_neg_of_pos_of_neg (by positivity) neg
    have leave : ∃ j : ℕ,j<N ∧ ¬v (T.z j)<1 := by
      by_contra! h
      exact (low N le_rfl h).not_gt pole
    let j := Nat.find leave
    obtain ⟨valid,notLow⟩ := Nat.find_spec leave
    have prior (i : ℕ) (hi : i<j) : v (T.z i)<1 := by
      by_contra! h
      exact Nat.find_min leave hi ⟨by omega,not_lt.mpr h⟩
    have zj := low j valid.le prior
    obtain ⟨unit,escape⟩ := (zero_step_split v (T.step j valid) zj).resolve_left (fun h => notLow h.1)
    refine ⟨j,⟨valid,zj,escape,prior⟩,?_⟩
    rintro k ⟨hk,zk,ek,pk⟩
    rcases lt_trichotomy k j with left|equal|right
    · have uk := (zero_step_split v (T.step k hk) zk).resolve_left (fun h => ek.ne h.2)
      exact False.elim ((prior k left).ne uk.1)
    · exact equal
    · exact False.elim ((pk j right).ne unit)
  · exact False.elim (pole.ne' (unit_trajectory T v unit N le_rfl))
  · exact Or.inl inf

end
end ConvexHoles.Tower
