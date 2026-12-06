import Nikodym.VarietyMatching

namespace Nikodym

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {d : ℕ}

/-- A geometric line through a rational point and having q rational points
can be parametrized over K with that point as parameter zero. -/
theorem rational_direction_of_line (p : Fin d → K) (L : Line E d)
    (hp : liftPoint E p ∈ L.val) (size : {x : Fin d → K | liftPoint E x ∈ L.val}.ncard = Fintype.card K) :
    ∃ v : Fin d → K, v ≠ 0 ∧ L.val = Set.range (linePoint (liftPoint E p) (liftPoint E v)) := by
  have existsOther : ∃ x : Fin d → K, liftPoint E x ∈ L.val ∧ x ≠ p := by
    by_contra! h
    have sub : {x : Fin d → K | liftPoint E x ∈ L.val} ⊆ {p} := fun x hx ↦ h x hx
    have card := Set.ncard_le_ncard sub
    rw [size,Set.ncard_singleton] at card
    exact (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K)).not_ge card
  obtain ⟨x,hx,ne⟩ := existsOther
  obtain ⟨a,w,_,eq⟩ := L.property
  rw [eq] at hp hx ⊢
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hx
  have diff : t-s ≠ 0 := by
    intro zero
    have eq := sub_eq_zero.mp zero
    have pts : liftPoint E x = liftPoint E p := by rw [← ht,← hs,eq]
    exact ne (funext fun j ↦ (algebraMap K E).injective (congrFun pts j))
  refine ⟨x-p,sub_ne_zero.mpr ne,?_⟩
  have coord (y : Fin d → K) (u : E) (h : a+u • w = liftPoint E y) (j : Fin d) :
      a j+u*w j = algebraMap K E (y j) := congrFun h j
  have id (u : E) : linePoint (liftPoint E p) (liftPoint E (x-p)) u =
      a + (s+u*(t-s)) • w := by
    funext j
    change algebraMap K E (p j) + u*algebraMap K E (x j-p j) = a j+(s+u*(t-s))*w j
    rw [map_sub,← coord _ _ hs j,← coord _ _ ht j]
    ring
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨(z-s)/(t-s),?_⟩
    rw [id,div_mul_cancel₀ _ diff]
    simp
  · rintro ⟨u,rfl⟩
    exact ⟨_,(id u).symm⟩

/-- Equivalence with the three geometric incidence conditions in §2.1. -/
theorem matchingIn_iff_geometric (V : Set (Fin d → E)) (P : Finset (Fin d → K)) :
    Nonempty (MatchingIn V P) ↔ ∃ L : P → Line E d,
      (∀ p, (L p).val ⊆ V ∧ {x : Fin d → K | liftPoint E x ∈ (L p).val}.ncard = Fintype.card K) ∧
      ∀ p x : P, liftPoint E x.val ∈ (L p).val ↔ x = p := by
  classical
  constructor
  · rintro ⟨M⟩
    let L (p : P) : Line E d := ⟨Set.range (linePoint (liftPoint E p.val) (liftPoint E (M.direction p))),
      liftPoint E p.val,liftPoint E (M.direction p),fun zero ↦ M.nonzero p
        (funext fun j ↦ (algebraMap K E).injective ((congrFun zero j).trans (map_zero _).symm)),rfl⟩
    refine ⟨L,fun p ↦ ⟨?_,?_⟩,?_⟩
    · rintro _ ⟨t,rfl⟩
      exact M.contained p t
    · have eq : {x : Fin d → K | liftPoint E x ∈ (L p).val} =
          {x : Fin d → K | ∃ t : E, liftPoint E x = linePoint (liftPoint E p.val) (liftPoint E (M.direction p)) t} := by
        ext
        simp [L,eq_comm]
      rw [eq]
      exact rational_line_ncard K p.val (M.direction p) (M.nonzero p)
    · intro p x
      constructor
      · rintro ⟨t,ht⟩
        obtain ⟨s,_,hs⟩ := rational_parameter (M.nonzero p) ht.symm
        have zero := M.isolated p s (hs ▸ x.property)
        apply Subtype.ext
        funext j
        have hj := congrFun hs.symm j
        change x.val j = p.val j + s*(M.direction p) j at hj
        simpa only [zero,zero_mul,add_zero] using hj
      · rintro rfl
        refine ⟨0,?_⟩
        funext j
        change _ + 0 * _ = _
        simp
  · rintro ⟨L,cond,inc⟩
    choose v nv eq using fun p : P ↦ rational_direction_of_line p.val (L p) ((inc p p).mpr rfl) (cond p).2
    refine ⟨⟨v,nv,fun p t ↦ (cond p).1 (eq p ▸ Set.mem_range_self t),?_⟩⟩
    intro p t ht
    let x : P := ⟨_,ht⟩
    have mem : liftPoint E x.val ∈ (L p).val := by rw [eq]; exact ⟨_,(lift_linePoint p.val (v p) t).symm⟩
    have points := congrArg Subtype.val ((inc p x).mp mem)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (nv p)
    have z : t * v p j = 0 := add_left_cancel ((congrFun points j).trans (add_zero _).symm)
    exact (mul_eq_zero.mp z).resolve_right hj

end Nikodym
