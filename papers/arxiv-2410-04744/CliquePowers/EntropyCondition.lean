import CliquePowers.EntropyBounds

namespace CliquePowers.Entropy
open Finset Real
noncomputable section
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem fst_mass (P : Law (β × γ)) (b : β) :
    (push P Prod.fst).mass b = ∑ c, P.mass (b,c) := by
  classical
  rw [push_mass,Fintype.sum_prod_type]
  have eq (t : β) : (∑ c, if (t,c).1=b then P.mass (t,c) else 0) =
      if t=b then ∑ c, P.mass (t,c) else 0 := by by_cases e : t=b <;> simp [e]
  simp_rw [eq]
  simp

/-- Conditioned subadditivity when the two conditional marginal laws agree.
The comparison law draws the two copies independently given their prefix. -/
theorem conditional_pair (P : Law α) (T : α → β) (X Y : α → γ)
    (same : push P (fun a => (T a,X a)) = push P (fun a => (T a,Y a))) :
    nats (push P (fun a => ((T a,X a),Y a))) ≤
      2*nats (push P (fun a => (T a,X a))) - nats (push P T) := by
  classical
  let D := push P T
  let M := push P (fun a => (T a,X a))
  let F := fun a => ((T a,X a),Y a)
  let J := push P F
  let w (v : (β × γ) × γ) := M.mass v.1 * M.mass (v.1.1,v.2) / D.mass v.1.1
  have row (t : β) : ∑ y, M.mass (t,y) = D.mass t := by
    rw [←fst_mass]; dsimp only [M]; rw [push_comp]; rfl
  have inside (b : β) (x : γ) : (∑ y, w ((b,x),y)) =
      M.mass (b,x)*(D.mass b*(D.mass b)⁻¹) := by
    simp only [w,div_eq_mul_inv,mul_assoc,←mul_sum,←sum_mul,row]
  have normalized : ∑ v, w v = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,inside,←sum_mul,row]
    rw [←D.total]
    apply sum_congr rfl
    intro t _
    by_cases h : D.mass t=0 <;> simp [h]
  have xpos (a : α) (h : 0<P.mass a) := push_mass_pos_of P (fun v => (T v,X v)) h
  have ypos (a : α) (h : 0<P.mass a) : 0<M.mass (T a,Y a) := by
    dsimp [M]; rw [same]; exact push_mass_pos_of P _ h
  have tpos (a : α) (h : 0<P.mass a) := push_mass_pos_of P T h
  have cap := log_partition J w (fun z => div_nonneg (mul_nonneg (M.nonneg _) (M.nonneg _)) (D.nonneg _))
    (fun v h => by
      obtain ⟨a,rfl,ha⟩ := (push_mass_pos_iff P F v).mp h
      exact div_pos (mul_pos (xpos a ha) (ypos a ha)) (tpos a ha))
  rw [normalized, log_one] at cap
  have point (a : α) : P.mass a * log (w (F a)) =
      P.mass a*log (M.mass (T a,X a))+P.mass a*log (M.mass (T a,Y a))-P.mass a*log (D.mass (T a)) := by
    rcases (P.nonneg a).eq_or_lt with e|h
    · simp [←e]
    · have ex : 0 < M.mass (T a,X a) := xpos a h
      have ey := ypos a h
      have et : 0 < D.mass (T a) := tpos a h
      change P.mass a * log (M.mass (T a,X a)*M.mass (T a,Y a)/D.mass (T a)) = _
      rw [log_div (mul_pos ex ey).ne' et.ne',log_mul ex.ne' ey.ne']
      ring
  have hx : nats M = -(∑ a, P.mass a*log (M.mass (T a,X a))) := nats_push P _
  have hy : nats M = -(∑ a, P.mass a*log (M.mass (T a,Y a))) := by
    dsimp [M]; rw [same]; exact nats_push P _
  have ht : nats D = -(∑ a, P.mass a*log (D.mass (T a))) := nats_push P _
  change nats J + (∑ z, (push P F).mass z * (fun z => log (w z)) z) ≤ 0 at cap
  rw [push_expect] at cap
  simp_rw [point] at cap
  rw [sum_sub_distrib,sum_add_distrib] at cap
  change nats J ≤ 2*nats M - nats D
  linarith

end
end CliquePowers.Entropy
