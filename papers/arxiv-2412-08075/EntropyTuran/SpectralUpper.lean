import EntropyTuran.SpectralMultiplier

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)} {k : ℕ}

/-- The upper-bound argument of Proposition 5.4 using the multiplier on the
positive-probability edges. Summing only these terms suffices for the inequality. -/
theorem upper_via_multiplier (uniform : Uniform A k) {p : ℝ} (hp : 0<p) (i : Fin k)
    (P : Law (Edge A k)) (opt : Maximizes p i P) :
    exp (logScore p i P) ≤ polynomial A k (coordinates (marginal i P) p) := by
  let q := edgeLaw P
  let M := marginal i P
  let x := coordinates M p
  obtain ⟨a,ap,ratio⟩ := source_multiplier uniform i P opt
  let Z : ℝ := k.factorial/a
  have fact : 0<(k.factorial:ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have zp : 0<Z := div_pos fact ap
  have weight (s : Edge A k) : P.mass s=q.mass s.1/k.factorial := congrArg (fun Q=>Q.mass s) (orderLaw_edgeLaw uniform P opt.1).symm
  have mon (s : Edge A k) : monomial x s=∏v∈s.1.val,x v := by
    rw [monomial]
    exact (Equiv.prod_comp s.2 (fun v=>x v.val)).trans (prod_attach _ _)
  have mass (s : Edge A k) (live : 0<P.mass s) : P.mass s*Z=monomial x s := by
    have qlive : 0<q.mass s.1 := (div_pos_iff_of_pos_right fact).mp ((weight s) ▸ live)
    rw [weight,ratio s.1 qlive,mon]
    dsimp [Z,x,M]
    field_simp
  have sumBound : Z≤polynomial A k x := by
    calc
      Z = ∑s,P.mass s*Z := by rw [←sum_mul,P.total,one_mul]
      _ ≤ _ := sum_le_sum (fun s _ => by
        rcases (P.nonneg s).eq_or_lt with zero|live
        · rw [←zero,zero_mul]; exact monomial_nonneg _ (coordinates_normalized _ hp).1 s
        · exact (mass s live).le)
  have row (s : Edge A k) : term (P.mass s) =
      P.mass s*log Z-p⁻¹*(P.mass s*∑j,log (M.mass (Ordered.tuple s j))) := by
    rcases (P.nonneg s).eq_or_lt with zero|live
    · simp [←zero,term]
    · have positive (j) : 0 < x (Ordered.tuple s j) := rpow_pos_of_pos (marginal_pos opt.1 i s live j) _
      have hlog := congrArg log (mass s live)
      rw [log_mul live.ne' zp.ne',monomial,log_prod (fun j _=>(positive j).ne')] at hlog
      have coord (j) : log (x (Ordered.tuple s j))=p⁻¹*log (M.mass (Ordered.tuple s j)) :=
        log_rpow (marginal_pos opt.1 i s live j) _
      simp only [coord,←mul_sum] at hlog
      dsimp [term]; nlinarith [congrArg (P.mass s * ·) hlog]
  have ent : nats P=log Z+(k:ℝ)/p*nats M := by
    change (∑s,term (P.mass s))=_
    simp only [row,sum_sub_distrib,←sum_mul,P.total,one_mul,←mul_sum]
    rw [uniform_order_sum opt.1 i (fun v=>log (M.mass v))]
    simp only [M,nats,term,sum_neg_distrib]
    ring
  change exp (nats P - _*nats M)≤_
  rwa [ent,add_sub_cancel_right,exp_log zp]

end
end EntropyTuran.Spectral
