import KKEntropy.Disjoint
import CliquePowers.EntropyDecrement

namespace KKEntropy
open CliquePowers.Entropy Finset Real
noncomputable section
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Proposition 2.8, dropping one observation. The comparison mass draws X
and Y independently given the observed T, including zero-probability rows. -/
theorem proposition2_8 (P : Law α) (T : α→β) (X : α→γ) (Y : α→δ) :
    given P Y (fun a => (T a,X a)) ≤ given P Y T := by
  classical
  let D := push P T
  let M := push P (fun a => (T a,X a))
  let K := push P (fun a => (T a,Y a))
  let F := fun a => ((T a,X a),Y a)
  let J := push P F
  let w (v : (β × γ) × δ) := M.mass v.1 * K.mass (v.1.1,v.2) / D.mass v.1.1
  have row (t : β) : ∑ y, M.mass (t,y) = D.mass t := by
    rw [←fst_mass]; dsimp only [M]; rw [push_comp]; rfl
  have rowK (t : β) : ∑ y, K.mass (t,y) = D.mass t := by
    rw [←fst_mass]; dsimp only [K]; rw [push_comp]; rfl
  have inside (b : β) (x : γ) : (∑ y, w ((b,x),y)) =
      M.mass (b,x)*(D.mass b*(D.mass b)⁻¹) := by
    simp only [w,div_eq_mul_inv,mul_assoc,←mul_sum,←sum_mul,rowK]
  have normalized : ∑ v, w v = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,inside,←sum_mul,row]
    rw [←D.total]
    apply sum_congr rfl
    intro t _
    by_cases h : D.mass t=0 <;> simp [h]
  have xpos (a : α) (h : 0<P.mass a) := push_mass_pos_of P (fun v => (T v,X v)) h
  have ypos (a : α) (h : 0<P.mass a) : 0<K.mass (T a,Y a) := push_mass_pos_of P _ h
  have tpos (a : α) (h : 0<P.mass a) := push_mass_pos_of P T h
  have cap := log_partition J w (fun z => div_nonneg (mul_nonneg (M.nonneg _) (K.nonneg _)) (D.nonneg _))
    (fun v h => by
      obtain ⟨a,rfl,ha⟩ := (push_mass_pos_iff P F v).mp h
      exact div_pos (mul_pos (xpos a ha) (ypos a ha)) (tpos a ha))
  rw [normalized, log_one] at cap
  have point (a : α) : P.mass a * log (w (F a)) =
      P.mass a*log (M.mass (T a,X a))+P.mass a*log (K.mass (T a,Y a))-P.mass a*log (D.mass (T a)) := by
    rcases (P.nonneg a).eq_or_lt with e|h
    · simp [←e]
    · have ex : 0 < M.mass (T a,X a) := xpos a h
      have ey := ypos a h
      have et : 0 < D.mass (T a) := tpos a h
      change P.mass a * log (M.mass (T a,X a)*K.mass (T a,Y a)/D.mass (T a)) = _
      rw [log_div (mul_pos ex ey).ne' et.ne',log_mul ex.ne' ey.ne']
      ring
  have hx : nats M = -(∑ a, P.mass a*log (M.mass (T a,X a))) := nats_push P _
  have hy : nats K = -(∑ a, P.mass a*log (K.mass (T a,Y a))) := nats_push P _
  have ht : nats D = -(∑ a, P.mass a*log (D.mass (T a))) := nats_push P _
  change nats J + (∑ z, (push P F).mass z * (fun z => log (w z)) z) ≤ 0 at cap
  rw [push_expect] at cap
  simp_rw [point] at cap
  rw [sum_sub_distrib,sum_add_distrib] at cap
  change nats J - nats M ≤ nats K - nats D
  linarith

/-- Conditioning on a finer observation decreases conditional entropy. -/
theorem given_finer (P : Law α) (Y : α→δ) (T : α→β) (U : α→γ)
    (fine : ∀ a b, U a=U b → T a=T b) : given P Y U ≤ given P Y T := by
  have joint := nats_fibers P (fun a => ((T a,U a),Y a)) (fun a => (U a,Y a))
    (by intro a b; simp only [Prod.mk.injEq]; exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fine a b h.1,h.1⟩,h.2⟩⟩)
  have tail := nats_fibers P (fun a => (T a,U a)) U
    (by intro a b; simp only [Prod.mk.injEq]; exact ⟨And.right,fun h => ⟨fine a b h,h⟩⟩)
  have bound := proposition2_8 P T U Y
  simpa only [given,joint,tail] using bound

/-- Proposition 2.9. A deterministic coordinate adds zero conditional entropy. -/
theorem proposition2_9 (P : Law α) (X : α→γ) (Y : α→β) (Z : α→δ)
    (f : γ×β→δ) (hZ : ∀ a, Z a=f (X a,Y a)) :
    given P (fun a => (X a,Z a)) Y = given P X Y := by
  unfold given
  congr 1
  apply nats_fibers
  intro a b
  simp only [Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by rw [hZ,hZ,h.1,h.2]⟩⟩

end
end KKEntropy
