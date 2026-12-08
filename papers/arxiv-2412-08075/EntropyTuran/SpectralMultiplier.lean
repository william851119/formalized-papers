import EntropyTuran.SpectralVariation
import EntropyTuran.SpectralRadius

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)} {k : ℕ}

def Maximizes (p : ℝ) (i : Fin k) (P : Law (Edge A k)) : Prop :=
  Symmetric P ∧ ∀Q : Law (Edge A k),Symmetric Q → logScore p i Q≤logScore p i P

theorem exists_maximizer {p : ℝ} (hp : 0<p) (i : Fin k) [Nonempty (Edge A k)] :
    ∃ P : Law (Edge A k), Maximizes p i P ∧ exp (logScore p i P)=entropyRadius A p i := by
  obtain ⟨x,h,z,_,ee,tight⟩ := common_max A hp i
  let P := productLaw x h.1 z
  refine ⟨P,⟨productLaw_symmetric x h.1 z,?_⟩,ee.symm⟩
  intro Q sq
  have R := exists_max_coordinates A hp i
  obtain ⟨y,hy,ypos,cap⟩ := R
  have eqR : radius A k p=polynomial A k y := IsGreatest.csSup_eq
    ⟨Or.inr ⟨y,hy,rfl⟩,by rintro _ (rfl|⟨v,hv,rfl⟩); exact ypos.le; exact cap _ hv⟩
  obtain ⟨_,bound,_⟩ := entropy_upper_eq hp i Q sq
  apply exp_le_exp.mp
  calc
    _ ≤ polynomial A k (coordinates (marginal i Q) p) := (exp_le_exp.mpr bound).trans_eq (exp_log ‹_›)
    _ ≤ polynomial A k y := cap _ (coordinates_normalized _ hp)
    _ = exp (logScore p i P) := eqR.symm.trans ((proposition5_4 A hp i).symm.trans ee)

/-- The source's Lagrange equation on the relative interior of the support face. -/
theorem source_multiplier (h : Uniform A k) {p : ℝ} (i : Fin k) (P : Law (Edge A k))
    (optimal : Maximizes p i P) :
    let q := edgeLaw P
    let x := coordinates (marginal i P) p
    ∃ α : ℝ,0<α ∧ ∀e : ↥A,0<q.mass e → q.mass e=α*∏v∈e.val,x v := by
  let q := edgeLaw P
  let M := marginal i P
  let x := coordinates M p
  have restored := orderLaw_edgeLaw h P optimal.1
  have maxQ (s : Law ↥A) : variableScore k p s.mass ≤ variableScore k p q.mass := by
    have cap := optimal.2 (orderLaw h s) (orderLaw_symmetric h s)
    rw [←restored,score_orderLaw,score_orderLaw] at cap
    exact (add_le_add_iff_left _).mp cap
  have mm (v : V) : M.mass v=incidenceMean k q.mass v := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i)) : (k:ℝ)≠0)).mpr
    rw [mul_comm]; simpa only [q,restored,M] using marginal_orderLaw h q i v
  have live (e : ↥A) (he : 0<q.mass e) (v : V) (hv : v∈e.val) : 0<M.mass v := by
    rw [mm]
    apply div_pos _ (Nat.cast_pos.mpr (Fin.pos i))
    exact he.trans_le (by simpa only [if_pos hv] using
      (single_le_sum (s:=univ) (f:=fun t : ↥A => if v∈t.val then q.mass t else 0)
        (fun t _=>by split <;> first | exact q.nonneg _ | exact le_rfl) (mem_univ e)))
  have logp (e : ↥A) (he : 0<q.mass e) :
      log (∏v∈e.val,x v) = p⁻¹*∑v∈e.val,log (incidenceMean k q.mass v) := by
    have positive (v : V) (hv : v∈e.val) : x v≠0 := (rpow_pos_of_pos (live e he v hv) p⁻¹).ne'
    rw [log_prod positive,mul_sum]
    apply sum_congr rfl
    intro v hv
    exact (log_rpow (live e he v hv) p⁻¹).trans (by rw [mm])
  obtain ⟨base,hb⟩ := support_nonempty q
  have bp := (mem_support q base).mp hb
  let a := log (q.mass base)-log (∏v∈base.val,x v)
  refine ⟨exp a, exp_pos _,?_⟩
  intro e he
  have eq := lagrange_log_ratio h i q maxQ e base he bp
  rw [←logp e he,←logp base bp] at eq
  have pos : 0<∏v∈e.val,x v := prod_pos (fun v hv=>rpow_pos_of_pos (live e he v hv) _)
  have logs : log (q.mass e)=a+log (∏v∈e.val,x v) := by dsimp [a]; linarith
  change q.mass e=exp a * ∏v∈e.val,x v
  calc
    _ = exp (log (q.mass e)) := (exp_log (show 0<q.mass e from he)).symm
    _ = _ := by rw [logs,exp_add,exp_log pos]

/-- At an entropy maximizer, every edge with positive product has positive mass.
This also justifies extending the multiplier formula beyond the support. -/
theorem optimum_product_law {p : ℝ} (hp : 0<p) (i : Fin k) (P : Law (Edge A k))
    (opt : Maximizes p i P) : let x := coordinates (marginal i P) p
    ∃ z : 0<polynomial A k x, P=productLaw x (coordinates_normalized _ hp).1 z := by
  obtain ⟨z,upper,eq⟩ := entropy_upper_eq hp i P opt.1
  refine ⟨z,eq.mp (le_antisymm upper ?_)⟩
  exact (productLaw_lower hp (coordinates_normalized _ hp) z i).trans
    (opt.2 _ (productLaw_symmetric _ _ _))

end
end EntropyTuran.Spectral
