import KKEntropy.PartialMain

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions CliquePowers Finset
open scoped Classical
noncomputable section

/-- A certificate for the minimum partial-shadow size f(r,m,k), on the
paper's countable ambient set. -/
structure Certificate (r m k : ℕ) (A H : Finset (Finset ℕ)) : Prop where
  top_size : A.card=m
  uniform_top : ∀S∈A,S.card=r
  uniform_shadow : ∀E∈H,E.card=r-1
  available : PartialShadow A H (r-k)

def achievable (r m k : ℕ) : Set ℕ := {b | ∃A H : Finset (Finset ℕ),Certificate r m k A H ∧ H.card=b}

def partialMinimum (r m k : ℕ) := sInf (achievable r m k)

private theorem certificate_exists (r m k : ℕ) (hr : 0<r) : (achievable r m k).Nonempty := by
  let N := m+r
  let vertices := range N
  let U := vertices.powersetCard r
  have enough : m≤U.card := by
    rw [card_powersetCard,card_range]
    have rN : r≤N := by dsimp [N]; omega
    have atLeast : N-r+1≤N.choose r := by
      obtain ⟨s,rs⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      rw [rs]
      have h : ∀ a b : ℕ,b+1≤a → a-b≤a.choose (b+1) := by
        intro a; induction a with
        | zero => intro b hb; omega
        | succ a ih =>
          intro b hb
          by_cases eq : b=a
          · subst b; simp
          · have h := ih b (by omega)
            have pos := Nat.choose_pos (show b≤a by omega)
            rw [Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one] at *; omega
      have step := h N s (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
    dsimp [N] at atLeast ⊢
    omega
  obtain ⟨A,sub,ac⟩ := exists_subset_card_eq enough
  let H := vertices.powersetCard (r-1)
  refine ⟨H.card,A,H,⟨ac,fun P hP => (mem_powersetCard.mp (sub hP)).2,
    fun E hE => (mem_powersetCard.mp hE).2,fun P hP => ?_⟩,rfl⟩
  obtain ⟨pSub,pc⟩ := mem_powersetCard.mp (sub hP)
  have fac : P.image P.erase⊆H.filter (fun E => E⊆P) := by
    rintro E hE
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hE
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans pSub,by rw [card_erase_of_mem hv,pc]⟩,
      erase_subset ..⟩
  have bound := card_le_card fac
  rw [card_image_of_injOn P.erase_injOn,pc] at bound
  omega

theorem minimum_certified (r m k : ℕ) (hr : 0<r) :
    ∃ A H : Finset (Finset ℕ), Certificate r m k A H ∧ H.card=partialMinimum r m k :=
  Nat.sInf_mem (certificate_exists r m k hr)

/-- The inequality in Theorem 1.7. At k=r the negative lower index denotes
zero. For d=r−k≥3 the imported proof constructs a real projected line
configuration and applies the sharp line theorem. -/
theorem theorem1_7_bound {r m k : ℕ} (hr : 0<r) (hm : 0<m) (hk : k≤r)
    (x : ℝ) (hx : ((r-k:ℕ):ℝ)≤x) (count : (m:ℝ)=realChoose x (r-k)) :
    (if k=r then 0 else realChoose x (r-k-1))≤(partialMinimum r m k:ℝ) := by
  obtain ⟨A,H,cert,eq⟩ := minimum_certified r m k hr
  have ne : A.Nonempty := card_pos.mp (cert.top_size ▸ hm)
  rw [←eq]
  exact theorem5_4 hr hk A H cert.uniform_top cert.uniform_shadow cert.available ne x hx
    (cert.top_size ▸ count)

/-- The printed equality characterization allows a nonintegral parameter at
k=r: one singleton is certified by an empty partial shadow and binom(1/2,0)=1. -/
theorem equality_endpoint_counterexample :
    Certificate 1 1 1 ({{0}} : Finset (Finset ℕ)) ∅ ∧ partialMinimum 1 1 1=0 ∧
    (1:ℝ)=realChoose (1/2) 0 ∧ ¬∃X : Finset ℕ,(X.card:ℝ)=1/2 := by
  have c : Certificate 1 1 1 ({{0}} : Finset (Finset ℕ)) ∅ := by
    constructor
    · simp
    · simp
    · simp
    · intro P _; simp
  refine ⟨c,Nat.eq_zero_of_le_zero (Nat.sInf_le (s:=achievable 1 1 1) ⟨{{0}},∅,c,rfl⟩),
    by simp [realChoose,falling],?_⟩
  rintro ⟨X,eq⟩
  rcases Nat.eq_zero_or_pos X.card with z|pos
  · rw [z] at eq; norm_num at eq
  · have h : (1:ℝ)≤X.card := by exact_mod_cast pos
    linarith

end
end TightJoints.SetTheory
