import EntropyTuran.SpectralCharacterization

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (A : Finset (Finset V)) {k : ℕ}

omit [Fintype V] in
/-- The normalizing constant in Claim 5.5 vanishes at the zero vertex weights. -/
theorem zero_partition (i : Fin k) : polynomial A k (fun _=>0)=0 := by
  have z (s : Edge A k) : monomial (fun _=>0) s=0 := prod_eq_zero (mem_univ i) rfl
  simp only [polynomial,z,sum_const_zero]

omit [Fintype V] in
/-- An edgeless k-graph admits no random edge with uniform ordering. -/
theorem edgeless_no_law [IsEmpty (Edge A k)] : IsEmpty (Law (Edge A k)) :=
  ⟨fun P=>by obtain ⟨s,_⟩ := support_nonempty P; exact isEmptyElim s⟩

/-- The oriented-link formula for the vertex marginal in Claim 5.5. -/
theorem productLaw_link (x : V→ℝ) (nn : ∀v,0≤x v) (z : 0<polynomial A k x)
    (i : Fin k) (v : V) :
    (marginal i (productLaw x nn z)).mass v = x v / polynomial A k x *
      ∑ s : Edge A k, if Ordered.tuple s i=v then ∏j∈univ.erase i,x (Ordered.tuple s j) else 0 := by
  rw [marginal,push_mass,mul_sum]
  apply sum_congr rfl
  intro s _
  by_cases hv : Ordered.tuple s i=v
  · simp only [if_pos hv,productLaw,monomial]
    rw [← mul_prod_erase _ (fun j=>x (Ordered.tuple s j)) (mem_univ i),hv]
    ring
  · simp [hv]

omit [Fintype V] in
theorem unordered_polynomial (h : Uniform A k) (x : V→ℝ) :
    polynomial A k x = (k.factorial:ℝ)*∑e∈A,∏v∈e,x v := by
  have row (e : ↥A) (o : Fin k ≃ ↥e.val) : monomial x (⟨e,o⟩ : Edge A k)=∏v∈e.val,x v :=
    (Equiv.prod_comp o (fun v=>x v.val)).trans (prod_attach _ _)
  rw [polynomial,Fintype.sum_sigma]
  simp only [row,sum_const,card_univ,orders_card h,nsmul_eq_mul,←mul_sum]
  exact congrArg ((k.factorial:ℝ)* ·) (sum_attach A (fun e=>∏v∈e,x v))

/-- The p=1 specialization of Example 5.3, including the conventional factorial
in the blowup density of a k-graph. -/
theorem radius_one (h : Uniform A k) :
    radius A k 1 = sSup (insert 0 {y | ∃x∈stdSimplex ℝ V,
      (k.factorial:ℝ)*(∑e∈A,∏v∈e,x v)=y}) := by
  unfold radius
  congr 2
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx.1,by simpa only [rpow_one] using hx.2⟩,(unordered_polynomial A h x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx.1,by simpa only [rpow_one] using hx.2⟩,unordered_polynomial A h x⟩

/-- Taking absolute values handles the signed real-coordinate reading of the
p-unit sphere, for every positive real p. -/
theorem signed_bound {p : ℝ} (hp : 0<p) (i : Fin k) (x : V→ℝ) (unit : (∑v,|x v|^p)=1) :
    polynomial A k x ≤ radius A k p := by
  cases isEmpty_or_nonempty (Edge A k) with
  | inl empty =>
    have z : radius A k p=0 := by
      apply IsGreatest.csSup_eq
      refine ⟨Or.inl rfl,?_⟩
      rintro y (rfl|⟨a,_,rfl⟩) <;> simp [polynomial]
    simp [polynomial,z]
  | inr nonempty =>
    obtain ⟨y,hy,pos,cap⟩ := exists_max_coordinates A hp i
    have high : radius A k p=polynomial A k y := IsGreatest.csSup_eq
      ⟨Or.inr ⟨y,hy,rfl⟩,by rintro _ (rfl|⟨v,hv,rfl⟩); exact pos.le; exact cap _ hv⟩
    rw [high]
    apply le_trans _ (cap (fun v=>|x v|) ⟨fun v=>abs_nonneg (x v),unit⟩)
    apply sum_le_sum
    intro s _
    exact (le_abs_self _).trans_eq (Finset.abs_prod ..)

/-- At p=k the score is the conditional entropy of the entire tuple given
its first entry. The tuple contains all the unrevealed coordinates. -/
theorem score_arity (i : Fin k) (P : Law (Edge A k)) :
    logScore k i P = given P id (fun s=>Ordered.tuple s i) := by
  have inj : Function.Injective (fun s : Edge A k => (Ordered.tuple s i,s)) :=
    fun _ _ eq => congrArg Prod.snd eq
  simp only [logScore,div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i)) : (k:ℝ)≠0),one_mul,given,
    id_eq,nats_push_inj _ _ inj,marginal]

end
end EntropyTuran.Spectral
