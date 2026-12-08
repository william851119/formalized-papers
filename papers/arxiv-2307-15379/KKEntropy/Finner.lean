import KKEntropy.Shearer

namespace KKEntropy
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {Ω J : Type*} [Fintype Ω] [Fintype J] {d : ℕ} {V : Fin d→Type*} [∀ i, Fintype (V i)]

private def weightLaw (w : Ω→ℝ) (nonneg : ∀ x,0≤w x) (pos : 0<∑ x,w x) : Law Ω where
  mass x := w x/(∑ y,w y)
  nonneg x := div_nonneg (nonneg x) pos.le
  total := by simp only [div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ pos.ne']

private theorem normalized_log (w : Ω→ℝ) (nonneg : ∀ x,0≤w x) (pos : 0<∑ x,w x) :
    let P := weightLaw w nonneg pos
    nats P + ∑ x, P.mass x*log (w x)=log (∑ x,w x) := by
  let P := weightLaw w nonneg pos
  have point (x : Ω) : term (P.mass x)+P.mass x*log (w x)=P.mass x*log (∑ z,w z) := by
    rcases (nonneg x).eq_or_lt with zero|positive
    · simp [P,weightLaw,←zero]
    · change -(P.mass x*log (w x/(∑ z,w z))) + _=_
      rw [log_div positive.ne' pos.ne']
      ring
  change (∑ x,term (P.mass x)) + _=_
  rw [←sum_add_distrib]
  change (∑ x, (term (P.mass x)+P.mass x*log (w x)))=_
  simp only [point,←sum_mul,P.total,one_mul]

/-- Restriction of a vector to the coordinates of one covering set. -/
def project (S : Finset (Fin d)) (x : ∀ i, V i) (i : S) := x i

/-- Finite counting-measure form of Theorem 5.6. Shearer's inequality,
applied with density proportional to the product on the left, gives
the weighted inequality for any cover of multiplicity at least k. -/
theorem finner_finite (S : J→Finset (Fin d)) {k : ℕ} (hk : 0<k)
    (cover : ∀ i, k≤(univ.filter (fun j => i∈S j)).card)
    (f : ∀ j, ((i : S j)→V i)→ℝ) (nonneg : ∀ j y, 0≤f j y) :
    (∑ x : ∀ i,V i, ∏ j, (f j (project (S j) x))^(1/(k:ℝ))) ≤
      ∏ j, (∑ y,f j y)^(1/(k:ℝ)) := by
  let w (x : ∀ i,V i) := ∏ j, (f j (project (S j) x))^(1/(k:ℝ))
  let b (j : J) := ∑ y, f j y
  have wn (x) : 0≤w x := prod_nonneg (fun j _ => rpow_nonneg (nonneg j _) _)
  have bn (j) : 0≤b j := sum_nonneg (fun y _ => nonneg j y)
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have invpos : 0<1/(k:ℝ) := one_div_pos.mpr kp
  change (∑ x,w x) ≤ ∏ j,(b j)^(1/(k:ℝ))
  rcases (sum_nonneg (fun x _ => wn x)).eq_or_lt with zero|positive
  · rw [←zero]
    exact prod_nonneg (fun j _ => rpow_nonneg (bn j) _)
  let P := weightLaw w wn positive
  let R (j : J) := push P (project (S j))
  have fpos (x : ∀ i,V i) (px : 0<P.mass x) (j : J) : 0<f j (project (S j) x) := by
    apply lt_of_le_of_ne (nonneg j _)
    intro zero
    have eq : w x=0 := prod_eq_zero (mem_univ j) (by rw [←zero,zero_rpow invpos.ne'])
    have := px
    simp [P,weightLaw,eq] at this
  have supp (j : J) (y) (py : 0<(R j).mass y) : 0<f j y := by
    obtain ⟨x,rfl,px⟩ := (push_mass_pos_iff P (project (S j)) y).mp py
    exact fpos x px j
  have bpos (j : J) : 0<b j := by
    obtain ⟨y,hy⟩ := support_nonempty (R j)
    exact (supp j y ((mem_support ..).mp hy)).trans_le
      (single_le_sum (fun i _ => nonneg j i) (mem_univ y))
  let G (j : J) := ∑ x, P.mass x*log (f j (project (S j) x))
  have cap (j : J) : nats (R j)+G j≤log (b j) := by
    have h := log_partition (R j) (f j) (nonneg j) (supp j)
    change nats (R j)+(∑ y, (push P (project (S j))).mass y * (fun z => log (f j z)) y)≤_ at h
    rw [push_expect] at h
    exact h
  have point (x : ∀ i,V i) : (k:ℝ)*(P.mass x*log (w x))=
      ∑ j, P.mass x*log (f j (project (S j) x)) := by
    rcases (P.nonneg x).eq_or_lt with zero|px
    · simp [←zero]
    · dsimp only [w]
      rw [log_prod (fun j _ => (rpow_pos_of_pos (fpos x px j) _).ne')]
      have logs (j : J) := log_rpow (fpos x px j) (1/(k:ℝ))
      simp_rw [logs]
      rw [←mul_sum,←mul_sum]
      field_simp
  have E : (k:ℝ)*(∑ x,P.mass x*log (w x))=∑ j,G j := by
    rw [mul_sum]
    simp_rw [point]
    exact sum_comm
  have sh := theorem2_4 P id S k cover
  have ent : nats (push P id)=nats P := nats_push_inj P id Function.injective_id
  rw [ent] at sh
  change (k:ℝ)*nats P≤∑ j,nats (R j) at sh
  have total := sum_le_sum (s:=univ) (fun j _ => cap j)
  rw [sum_add_distrib] at total
  have ident := normalized_log w wn positive
  change nats P + _=_ at ident
  have logbound : log (∑ x,w x) ≤ (∑ j, log (b j))/(k:ℝ) := by
    apply (le_div_iff₀ kp).mpr
    rw [←ident,mul_comm,mul_add,E]
    linarith only [sh,total]
  calc
    _ = exp (log (∑ x,w x)) := (exp_log positive).symm
    _ ≤ _ := exp_le_exp.mpr logbound
    _ = _ := by
      rw [div_eq_mul_inv,sum_mul,exp_sum]
      apply prod_congr rfl
      intro j _
      rw [one_div,rpow_def_of_pos (bpos j)]

end
end KKEntropy
