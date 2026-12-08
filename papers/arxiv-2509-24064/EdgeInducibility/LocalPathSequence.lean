import EdgeInducibility.LocalPathIteration
import EdgeInducibility.DensityScale

namespace EdgeInducibility.LocalGraph.PathHost
open Finset Filter
open scoped Classical Topology
noncomputable section

private def finCopy {V : Type*} [Fintype V] (H : LocalGraph V) {n : ℕ} (card : Fintype.card V=n) :=
  H.clone (Fintype.equivFinOfCardEq card).symm

private theorem finCopy_count {V : Type*} [Fintype V] (H : LocalGraph V) {n : ℕ} (card : Fintype.card V=n) :
    copies pathThree (finCopy H card)=copies pathThree H := by
  let e := Fintype.equivFinOfCardEq card
  let iso : H.Iso (finCopy H card) :=
    ⟨e,fun _=>Equiv.refl _,by intro u v i j; simp [finCopy,clone,e]⟩
  exact (copies_le_of_iso _ iso.symm).antisymm (copies_le_of_iso _ iso)

private theorem host_card (k : ℕ) : Fintype.card (Host k)=4*k := by
  simp only [Host,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

private def insertBoth {k : ℕ} (H : {A : LocalGraph (Fin k) // A.Acyclic}) :
    {G : LocalGraph (Host k) // G.Acyclic} :=
  ⟨enlarge H.val (enlarge_acyclic H.prop).choose,(enlarge_acyclic H.prop).choose_spec⟩

/-- The recursively constructed hosts H_(4^t) of Theorem 4.13. -/
def stage : (t : ℕ) → {G : LocalGraph (Fin (4^(t+1))) // G.Acyclic}
  | 0 => ⟨finCopy (baseGraph 1) (by rw [host_card]; decide),acyclic_clone (acyclic_clone (skeleton_acyclic _) _) _⟩
  | t+1 =>
    let B := insertBoth (stage t)
    ⟨finCopy B.val (by rw [host_card,pow_succ 4 (t+1),Nat.mul_comm]),acyclic_clone B.prop _⟩

def stageCopies (t : ℕ) := copies pathThree (stage t).val

theorem stage_initial : stageCopies 0=3 := by
  unfold stageCopies stage
  rw [finCopy_count]
  have h := base_count_exact 1
  norm_num at h
  exact_mod_cast (by linarith : (copies pathThree (baseGraph 1):ℝ)=3)

theorem stage_next (t : ℕ) : stageCopies (t+1)=copies pathThree (baseGraph (4^(t+1)))+2*stageCopies t := by
  unfold stageCopies
  conv_lhs => rw [stage]
  rw [finCopy_count]
  exact exact_enlarge _ _

theorem stage_closed_form (t : ℕ) :
    (stageCopies t:ℝ)=(320/93)*(64:ℝ)^t-(2/3)*(4:ℝ)^t+(7/31)*(2:ℝ)^t := by
  induction t with
  | zero => rw [stage_initial]; norm_num
  | succ t ih =>
    rw [stage_next,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ih]
    have eq := base_count_exact (4^(t+1))
    push_cast at eq
    simp only [pow_succ _ t] at eq ⊢
    rw [mul_pow] at eq
    have p : ((4:ℝ)^t)^3=64^t := by rw [←pow_mul,pow_mul']; norm_num
    rw [p] at eq
    linarith

/-- The first proportion is already larger than its limit. -/
theorem initial_density : (stageCopies 0:ℝ)/((4:ℕ).choose 3:ℝ)=3/4 := by rw [stage_initial]; norm_num [Nat.choose]

theorem stage_density_limit : Tendsto (fun t : ℕ=>(stageCopies t:ℝ)/((4^(t+1)).choose 3:ℝ))
    atTop (𝓝 (10/31)) := by
  let n (t : ℕ) := 4^(t+1)
  have reducing {a : ℝ} (nonneg : 0≤a) (lt : a<1) :
      Tendsto (fun t : ℕ=>a^t) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one nonneg lt
  have p16 := (reducing (a:=1/16) (by norm_num) (by norm_num)).const_mul (1/96)
  have p32 := (reducing (a:=1/32) (by norm_num) (by norm_num)).const_mul (7/1984)
  have limit := ((tendsto_const_nhds (x:=(5/93:ℝ))).sub p16).add p32
  have power : Tendsto (fun t : ℕ=>(stageCopies t:ℝ)/(n t:ℝ)^3) atTop (𝓝 (5/93)) := by
    norm_num at limit
    apply limit.congr
    intro t
    simp only [n,Nat.cast_pow,Nat.cast_ofNat,stage_closed_form]
    have p : ((4:ℝ)^t)^3=64^t := by rw [←pow_mul,pow_mul']; norm_num
    rw [pow_succ (4:ℝ) t,mul_pow,p,show (1/16:ℝ)=4/64 by norm_num,
      show (1/32:ℝ)=2/64 by norm_num,div_pow,div_pow]
    field_simp
    ring
  have grows : Tendsto n atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(4:ℕ))).comp
    (tendsto_add_atTop_nat 1)
  have denominator := (choose_ratio_limit 3).comp grows
  norm_num [Nat.factorial] at denominator
  have ratio := power.div denominator (by norm_num)
  norm_num at ratio
  apply ratio.congr
  intro t
  change ((stageCopies t:ℝ)/(n t:ℝ)^3)/((n t).choose 3/(n t:ℝ)^3) = _
  have pos : 0<(n t:ℝ) := by dsimp [n]; positivity
  rw [div_div_div_cancel_right₀ ((pow_pos pos 3).ne')]
theorem first_drop : (stageCopies 1:ℝ)/((16:ℕ).choose 3:ℝ) <
    (stageCopies 0:ℝ)/((4:ℕ).choose 3:ℝ) := by
  rw [initial_density,stage_closed_form]
  norm_num [Nat.choose]

/-- The uniterated four-class graphs have limiting path density 5/16. -/
theorem base_density_limit : Tendsto (fun k : ℕ=>(copies pathThree (baseGraph k):ℝ)/
    ((4*k).choose 3:ℝ)) atTop (𝓝 (5/16)) := by
  have reciprocal : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l := ((tendsto_const_nhds (x:=(10:ℝ))).sub (reciprocal.pow 2)).div_const 192
  norm_num at l
  have power : Tendsto (fun k : ℕ => (copies pathThree (baseGraph k):ℝ)/((4*k:ℕ):ℝ)^3)
      atTop (𝓝 (5/96)) := by
    apply l.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have pos : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
    have eq := base_count_exact k
    push_cast
    field_simp
    nlinarith [eq]
  have grows : Tendsto (fun k : ℕ=>4*k) atTop atTop :=
    tendsto_atTop_mono (fun k=>by omega : ∀k:ℕ, k≤4*k) tendsto_id
  have denominator := (choose_ratio_limit 3).comp grows
  norm_num [Nat.factorial] at denominator
  have ratio := power.div denominator (by norm_num)
  norm_num at ratio
  apply ratio.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  change ((copies pathThree (baseGraph k):ℝ)/(4*(k:ℝ))^3)/
    ((4*k).choose 3/((4*k:ℕ):ℝ)^3) = _
  have pos : 0<((4*k:ℕ):ℝ) := by exact_mod_cast (by omega : 0<4*k)
  push_cast at pos ⊢
  rw [div_div_div_cancel_right₀ ((pow_pos pos 3).ne')]
end
end EdgeInducibility.LocalGraph.PathHost
