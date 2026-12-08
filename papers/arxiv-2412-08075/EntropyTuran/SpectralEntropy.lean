import EntropyTuran.SpectralLaw

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)} {k : ℕ}

/-- Claim 5.5, in the paper's units. Only the positive-mass vertices contribute. -/
theorem claim5_5 {p : ℝ} (hp : 0<p) (x : V→ℝ) (nn : ∀v,0≤x v)
    (z : 0<polynomial A k x) (i : Fin k) :
    let P := productLaw x nn z
    let M := marginal i P
    bits P - (k:ℝ)/p * bits M =
      log (polynomial A k x) / log 2 -
       (k:ℝ)/p * ∑ v,M.mass v * (log ((x v)^p / M.mass v) / log 2) := by
  let P := productLaw x nn z
  let M := marginal i P
  have id (v : V) : M.mass v * log ((x v)^p/M.mass v) =
      p * (M.mass v * log (x v)) + term (M.mass v) := by
    rcases (M.nonneg v).eq_or_lt with h|h
    · simp [←h,term]
    · have xp := productLaw_marginal_support x nn z i v h
      rw [log_div (rpow_pos_of_pos xp p).ne' h.ne',log_rpow xp,term]
      ring
  have sumId : (∑v,M.mass v*log ((x v)^p/M.mass v)) =
      p * (∑v,M.mass v * log (x v)) + nats M := by
    simp only [id,sum_add_distrib,←mul_sum,nats]
  change nats P / log 2 - _*(nats M /log 2) = _ - _*∑v,M.mass v*(log ((x v)^p/M.mass v)/log 2)
  have sc : (∑v,M.mass v*(log ((x v)^p/M.mass v)/log 2)) =
      (p*(∑v,M.mass v*log (x v))+nats M)/log 2 := by
    simpa only [div_eq_mul_inv,←mul_assoc,←sum_mul] using congrArg (· / log 2) sumId
  rw [sc,product_entropy x nn z i]
  field_simp [hp.ne',(log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

def Normalized (p : ℝ) (x : V→ℝ) : Prop := (∀v,0≤x v) ∧ (∑v,(x v)^p)=1

def coordinates (M : Law V) (p : ℝ) (v : V) : ℝ := M.mass v ^ p⁻¹

omit [DecidableEq V] in
theorem coordinates_normalized (M : Law V) {p : ℝ} (hp : 0<p) : Normalized p (coordinates M p) := by
  refine ⟨fun v => rpow_nonneg (M.nonneg v) _,?_⟩
  simpa only [coordinates,←rpow_mul (M.nonneg _),inv_mul_cancel₀ hp.ne',rpow_one] using M.total

theorem productLaw_lower {p : ℝ} (hp : 0<p) {x : V→ℝ} (h : Normalized p x)
    (z : 0<polynomial A k x) (i : Fin k) :
    log (polynomial A k x) ≤ logScore p i (productLaw x h.1 z) := by
  let P := productLaw x h.1 z
  let M := marginal i P
  let Q : Law V := ⟨fun v=>x v^p,fun v=>rpow_nonneg (h.1 v) p,h.2⟩
  have row (v : V) : M.mass v * log (Q.mass v)=p*(M.mass v*log (x v)) := by
    rcases (M.nonneg v).eq_or_lt with zero|live
    · simp [←zero]
    · change _*log ((x v)^p)=_
      rw [log_rpow (productLaw_marginal_support x h.1 z i v live)]
      ring
  have gib := (gibbs M Q (fun v live => rpow_pos_of_pos (productLaw_marginal_support x h.1 z i v live) p)).1
  simp_rw [row,←mul_sum] at gib
  rw [logScore,product_entropy x h.1 z i]
  have scaled := mul_le_mul_of_nonneg_left gib (div_nonneg (Nat.cast_nonneg k) hp.le)
  change _≤_ - _ * nats M
  field_simp [hp.ne'] at scaled ⊢
  nlinarith

theorem entropy_upper_eq {p : ℝ} (hp : 0<p) (i : Fin k) (P : Law (Edge A k)) (symm : Symmetric P) :
    let x := coordinates (marginal i P) p
    ∃ z : 0<polynomial A k x,
      logScore p i P ≤ log (polynomial A k x) ∧
      (logScore p i P = log (polynomial A k x) ↔
        P = productLaw x (coordinates_normalized _ hp).1 z) := by
  let M := marginal i P
  let x := coordinates M p
  have nn := (coordinates_normalized M hp).1
  have onSupport (s : Edge A k) (live : 0<P.mass s) (j : Fin k) : 0<x (Ordered.tuple s j) :=
    rpow_pos_of_pos (marginal_pos symm i s live j) _
  obtain ⟨s,hs⟩ := support_nonempty P
  have pos (s : Edge A k) (live : 0<P.mass s) : 0<monomial x s := prod_pos (fun j _ => onSupport s live j)
  have z : 0<polynomial A k x := (pos s ((mem_support ..).mp hs)).trans_le
    (single_le_sum (fun t _ => monomial_nonneg x nn t) (mem_univ s))
  let Q := productLaw x nn z
  have avg : (∑s,P.mass s*∑j,log (M.mass (Ordered.tuple s j))) = -(k:ℝ)*nats M := by
    rw [uniform_order_sum symm i (fun v=>log (M.mass v))]
    simp only [nats,term,sum_neg_distrib,neg_mul_neg]
    rfl
  have row (s : Edge A k) : P.mass s*log (Q.mass s) =
      p⁻¹*(P.mass s*∑j,log (M.mass (Ordered.tuple s j))) - P.mass s*log (polynomial A k x) := by
    rcases (P.nonneg s).eq_or_lt with zero|h
    · simp [←zero]
    · change _*log (monomial x s/polynomial A k x)=_
      rw [log_div (pos s h).ne' z.ne',monomial,log_prod (fun j _ => (onSupport s h j).ne')]
      have logged (j) : log (x (Ordered.tuple s j)) = p⁻¹*log (M.mass (Ordered.tuple s j)) :=
        log_rpow (marginal_pos symm i s h j) _
      simp only [logged,←mul_sum]
      ring
  have cross : -(∑s,P.mass s*log (Q.mass s)) = log (polynomial A k x) + (k:ℝ)/p*nats M := by
    simp only [row,sum_sub_distrib,←mul_sum,←sum_mul,P.total,one_mul,avg]
    ring
  have gib := gibbs P Q (fun s h=>div_pos (pos s h) z)
  rw [cross] at gib
  refine ⟨z,sub_le_iff_le_add.mpr gib.1,?_⟩
  change nats P-_ = _ ↔ P=Q
  rw [sub_eq_iff_eq_add,gib.2]
  exact ⟨Law.ext_mass,fun h _=>by rw [h]⟩

end
end EntropyTuran.Spectral
