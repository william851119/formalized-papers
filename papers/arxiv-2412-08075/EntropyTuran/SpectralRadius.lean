import EntropyTuran.SpectralEntropy

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real Set
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (A : Finset (Finset V)) {k : ℕ}

/-- Maximize the ordered-edge polynomial on the nonnegative p-unit sphere.
Adjoining zero gives the same convention for every edgeless graph. -/
def radius (k : ℕ) (p : ℝ) : ℝ :=
  sSup (insert 0 {y | ∃ x : V→ℝ, Normalized p x ∧ polynomial A k x=y})

def entropyRadius (p : ℝ) (i : Fin k) : ℝ :=
  sSup (insert 0 {y | ∃ P : Law (Edge A k), Symmetric P ∧ exp (logScore p i P)=y})

theorem score_bits (p : ℝ) (i : Fin k) (P : Law (Edge A k)) :
    (2:ℝ)^(bits P-(k:ℝ)/p*bits (marginal i P)) = exp (logScore p i P) := by
  unfold bits logScore
  rw [←mul_div_assoc,←sub_div,two_rpow_bits]

theorem exists_max_coordinates {p : ℝ} (hp : 0<p) (i : Fin k) [Nonempty (Edge A k)] :
    ∃ x : V→ℝ, Normalized p x ∧ 0<polynomial A k x ∧
      ∀ y,Normalized p y → polynomial A k y≤polynomial A k x := by
  let s : Edge A k := Classical.arbitrary _
  haveI : Nonempty V := ⟨Ordered.tuple s i⟩
  let f (a : V→ℝ) := polynomial A k (fun v=>a v^p⁻¹)
  have cont : Continuous f := by
    apply continuous_finsetSum
    intro t _
    apply continuous_finsetProd
    intro j _
    exact (Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).comp (continuous_apply _)
  let u := uniform (univ : Finset V) univ_nonempty
  have uIn : u.mass∈stdSimplex ℝ V := ⟨u.nonneg,u.total⟩
  obtain ⟨a,ha,maxA⟩ := (isCompact_stdSimplex ℝ V).exists_isMaxOn ⟨u.mass,uIn⟩ cont.continuousOn
  let Q : Law V := ⟨a,ha.1,ha.2⟩
  have live (v : V) : 0<u.mass v := by
    change 0 < (uniform (univ : Finset V) univ_nonempty).mass v
    rw [uniform_mass,if_pos (Finset.mem_univ v),card_univ]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α:=V)))
  have upos : 0<f u.mass := by
    apply lt_of_lt_of_le (b:=monomial (coordinates u p) s)
    · exact prod_pos (fun j _=>rpow_pos_of_pos (live _) _)
    · exact single_le_sum (fun t _ => monomial_nonneg _ (coordinates_normalized u hp).1 t) (mem_univ s)
  refine ⟨coordinates Q p,coordinates_normalized Q hp,upos.trans_le (maxA uIn),?_⟩
  intro y hy
  have fy : f (fun v => y v^p)=polynomial A k y := by
    change polynomial A k _=_
    congr 1
    funext v
    rw [←rpow_mul (hy.1 v),mul_inv_cancel₀ hp.ne',rpow_one]
  rw [←fy]
  exact maxA (show (fun v=>y v^p)∈stdSimplex ℝ V from ⟨fun v=>rpow_nonneg (hy.1 v) _,hy.2⟩)

/-- Both suprema on a nonempty graph are attained. The optimizers can be chosen
as a common pair related by the product law in Claim 5.5. -/
theorem common_max {p : ℝ} (hp : 0<p) (i : Fin k) [Nonempty (Edge A k)] :
    ∃ x : V→ℝ, ∃ h : Normalized p x, ∃ z : 0<polynomial A k x,
      radius A k p=polynomial A k x ∧
      entropyRadius A p i=exp (logScore p i (productLaw x h.1 z)) ∧
      exp (logScore p i (productLaw x h.1 z))=polynomial A k x := by
  obtain ⟨x,h,z,maxX⟩ := exists_max_coordinates A hp i
  let P := productLaw x h.1 z
  have symm : Symmetric P := productLaw_symmetric x h.1 z
  have upper (Q : Law (Edge A k)) (sq : Symmetric Q) : exp (logScore p i Q)≤polynomial A k x := by
    obtain ⟨zz,cap,_⟩ := entropy_upper_eq hp i Q sq
    exact ((exp_le_exp.mpr cap).trans_eq (exp_log zz)).trans (maxX _ (coordinates_normalized _ hp))
  have tight : exp (logScore p i P)=polynomial A k x :=
    le_antisymm (upper P symm) ((exp_log z).symm.trans_le (exp_le_exp.mpr (productLaw_lower hp h z i)))
  refine ⟨x,h,z,IsGreatest.csSup_eq ⟨Or.inr ⟨x,h,rfl⟩,?_⟩,
    IsGreatest.csSup_eq ⟨Or.inr ⟨P,symm,rfl⟩,?_⟩,tight⟩
  · rintro y (rfl|⟨v,hv,rfl⟩)
    · exact z.le
    · exact maxX v hv
  · rintro y (rfl|⟨Q,sq,rfl⟩)
    · exact (exp_pos _).le
    · exact (upper Q sq).trans_eq tight.symm

/-- Proposition 5.4, including 0<p<1. On an edgeless graph both suprema are zero. -/
theorem proposition5_4 {p : ℝ} (hp : 0<p) (i : Fin k) :
    entropyRadius A p i = radius A k p := by
  cases isEmpty_or_nonempty (Edge A k) with
  | inr h =>
    obtain ⟨x,hx,hz,r,e,t⟩ := common_max A hp i
    exact e.trans (t.trans r.symm)
  | inl h =>
    have e : IsGreatest (insert 0 {y | ∃ P : Law (Edge A k), Symmetric P ∧ exp (logScore p i P)=y}) 0 := by
      refine ⟨Or.inl rfl,?_⟩
      rintro y (rfl|⟨P,_⟩)
      · exact le_rfl
      · obtain ⟨s,_⟩ := support_nonempty P
        exact isEmptyElim s
    have r : IsGreatest (insert 0 {y | ∃ x : V→ℝ, Normalized p x ∧ polynomial A k x=y}) 0 := by
      refine ⟨Or.inl rfl,?_⟩
      rintro y (rfl|⟨x,_,rfl⟩)
      · exact le_rfl
      · simp [polynomial]
    exact e.csSup_eq.trans r.csSup_eq.symm

end
end EntropyTuran.Spectral
