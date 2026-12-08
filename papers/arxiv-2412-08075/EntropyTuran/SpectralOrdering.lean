import EntropyTuran.SpectralLaw

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)} {k : ℕ}

omit [Fintype V] in
theorem orders_card (h : Uniform A k) (S : ↥A) : Fintype.card (Fin k ≃ ↥S.val)=k.factorial := by
  rw [Fintype.card_equiv (S.val.equivFinOfCardEq (h _ S.property)).symm,Fintype.card_fin]

def orderLaw (h : Uniform A k) (q : Law ↥A) : Law (Edge A k) where
  mass s := q.mass s.1 / k.factorial
  nonneg s := div_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp [orders_card h, mul_div_cancel₀, Nat.factorial_ne_zero]
    exact q.total

omit [Fintype V] in
theorem orderLaw_symmetric (h : Uniform A k) (q : Law ↥A) : Symmetric (orderLaw h q) := by
  intro e
  apply Law.ext_mass
  intro s
  rw [push_mass]
  simp only [Equiv.apply_eq_iff_eq_symm_apply,sum_ite_eq',mem_univ,if_true]
  rfl

def edgeLaw (P : Law (Edge A k)) : Law ↥A := push P Sigma.fst

omit [Fintype V] in
theorem edgeLaw_mass (P : Law (Edge A k)) (S : ↥A) :
    (edgeLaw P).mass S=∑o : Fin k ≃ ↥S.val,P.mass ⟨S,o⟩ := by
  rw [edgeLaw,push_mass,Fintype.sum_sigma]
  have f (t : ↥A) : (∑o : Fin k ≃ ↥t.val, if t=S then P.mass ⟨t,o⟩ else 0) =
      if t=S then ∑o : Fin k ≃ ↥t.val,P.mass ⟨t,o⟩ else 0 := by by_cases eq : t=S <;> simp [eq]
  simp only [f,sum_ite_eq',mem_univ,if_true]

omit [Fintype V] in
theorem orderLaw_edgeLaw (h : Uniform A k) (P : Law (Edge A k)) (symm : Symmetric P) :
    orderLaw h (edgeLaw P)=P := by
  apply Law.ext_mass
  rintro ⟨S,o⟩
  have same (u : Fin k ≃ ↥S.val) : P.mass ⟨S,u⟩=P.mass ⟨S,o⟩ := by
    let e := u.trans o.symm
    have he : Ordered.reindex e (⟨S,o⟩ : Edge A k)=⟨S,u⟩ := by
      apply Ordered.tuple_distinguishes
      funext j
      rw [Ordered.reindex_tuple]
      change (o (o.symm (u j))).val=(u j).val
      rw [o.apply_symm_apply]
    have eq := congrArg (fun L => L.mass (Ordered.reindex e ⟨S,o⟩)) (symm e)
    rw [push_mass] at eq
    simp only [EmbeddingLike.apply_eq_iff_eq, sum_ite_eq',mem_univ,if_true] at eq
    exact ((congrArg P.mass he).symm.trans eq.symm)
  change (edgeLaw P).mass S / k.factorial=P.mass ⟨S,o⟩
  rw [edgeLaw_mass]; simp [same,orders_card h,Nat.factorial_ne_zero]

omit [Fintype V] in
theorem orderLaw_entropy (h : Uniform A k) (q : Law ↥A) :
    nats (orderLaw h q)=log (k.factorial:ℝ)+nats q := by
  have fp : 0<(k.factorial:ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have row (s : ↥A) : (k.factorial:ℝ)*term (q.mass s/k.factorial)=
      q.mass s*log (k.factorial:ℝ)+term (q.mass s) := by
    rcases (q.nonneg s).eq_or_lt with zero|live
    · simp [←zero,term]
    · simp only [term,log_div live.ne' fp.ne']; field_simp; ring
  change (∑s : Edge A k,term (q.mass s.1/k.factorial))=_
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,orders_card h,nsmul_eq_mul,row,sum_add_distrib,←sum_mul,q.total,one_mul,nats]

/-- The first-coordinate distribution is the mean incidence vector of the random edge. -/
theorem marginal_orderLaw (h : Uniform A k) (q : Law ↥A) (i : Fin k) (v : V) :
    (k:ℝ)*(marginal i (orderLaw h q)).mass v =
      ∑ e : ↥A,if v∈e.val then q.mass e else 0 := by
  let g (u : V) : ℝ := if u=v then 1 else 0
  have row (s : Edge A k) : ∑j,g (Ordered.tuple s j) = if v∈s.1.val then 1 else 0 := by
    change ∑j,(if (s.2 j).val=v then (1:ℝ) else 0)=_
    rw [Equiv.sum_comp s.2 (fun u : ↥s.1.val => if u.val=v then (1:ℝ) else 0)]
    by_cases yes : v∈s.1.val
    · simpa [yes,Subtype.ext_iff] using (Finset.sum_ite_eq' (s:=univ) (⟨v,yes⟩ : ↥s.1.val) (fun _=>(1:ℝ)))
    · simp [yes,fun (u : ↥s.1.val) => show u.val≠v from fun eq=>yes (eq ▸ u.property)]
  have eq := (uniform_order_sum (orderLaw_symmetric h q) i g).symm
  have left : (∑u,(marginal i (orderLaw h q)).mass u*g u)=(marginal i (orderLaw h q)).mass v := by
    simp only [g,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,if_true]
  rw [left] at eq
  rw [eq]; simp_rw [row]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  by_cases hv : v∈s.val <;> simp [hv,orderLaw,orders_card h,mul_div_cancel₀,Nat.factorial_ne_zero]

end
end EntropyTuran.Spectral
