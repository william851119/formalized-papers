import AffineStats.Grassmann
import AffineStats.Nice
import Mathlib.Algebra.Field.ZMod

/-! Counting the nice subspaces in §3 by extending a frame with a distinguished
nonzero vector. The distinguished vector occurs in the last slot, so extension
by Fin.cons preserves that slot. -/

namespace AffineStats

open Module Function
open scoped BigOperators Classical

private abbrev K := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module K V]


private abbrev SeededFrame (γ : V) (j : ℕ) := {v : Fin (j+1) → V //
  LinearIndependent K v ∧ v (Fin.last j) = γ}

private def carried {γ : V} {j : ℕ} (p : SeededFrame γ j) :=
  Submodule.span K (Set.range p.val)

private theorem carried_dim {γ : V} {j : ℕ} (p : SeededFrame γ j) :
    finrank K (carried p) = j+1 := by simpa [carried] using finrank_span_eq_card p.property.1

private theorem carried_seed {γ : V} {j : ℕ} (p : SeededFrame γ j) : γ ∈ carried p :=
  Submodule.subset_span ⟨_,p.property.2⟩

private abbrev Next {γ : V} {j : ℕ} (p : SeededFrame γ j) := {y : V // y ∉ carried p}

private def extendFrame {γ : V} {j : ℕ} (p : SeededFrame γ j) (y : Next p) : SeededFrame γ (j+1) :=
  ⟨Fin.cons y.val p.val, p.property.1.fin_cons y.property,
    by rw [← Fin.succ_last, Fin.cons_succ, p.property.2]⟩

private def splitFrame (γ : V) (j : ℕ) : SeededFrame γ (j+1) ≃ ((p : SeededFrame γ j) × Next p) where
  toFun v := ⟨⟨Fin.tail v.val, (linearIndependent_fin_succ.mp v.property.1).1, v.property.2⟩,
    ⟨v.val 0,(linearIndependent_fin_succ.mp v.property.1).2⟩⟩
  invFun p := extendFrame p.1 p.2
  left_inv v := Subtype.ext (Fin.cons_self_tail v.val)
  right_inv p := by
    rcases p with ⟨⟨v,hv⟩,⟨y,hy⟩⟩
    simp only [extendFrame, Fin.cons_zero, Fin.tail_cons, Sigma.mk.inj_iff, heq_eq_eq, and_self]

private abbrev Clean {γ : V} {j : ℕ} (T : Set V) (p : SeededFrame γ j) :=
  ∀ z ∈ T, z ∈ carried p → z = 0 ∨ z = γ

private abbrev CleanFrame (T : Set V) (γ : V) (j : ℕ) := {p : SeededFrame γ j // Clean T p}

private def seedFrame (γ : V) (hγ : γ ≠ 0) : SeededFrame γ 0 :=
  ⟨fun _ : Fin 1 => γ, (linearIndependent_unique_iff (ι := Fin 1)).mpr hγ, rfl⟩

private theorem seed_only {γ : V} (hγ : γ ≠ 0) (p : SeededFrame γ 0) : p = seedFrame γ hγ := by
  apply Subtype.ext
  funext i
  rw [show i = Fin.last 0 by apply Fin.ext; omega]
  exact p.property.2

private theorem seed_clean (T : Set V) {γ : V} (hγ : γ ≠ 0) : Clean T (seedFrame γ hγ) := by
  intro z _ hz
  change z ∈ Submodule.span K (Set.range (fun _ : Fin 1 => γ)) at hz
  rw [Set.range_const] at hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rcases (by decide : ∀ c : K, c=0 ∨ c=1) c with rfl | rfl <;> simp

variable [Finite V]

private theorem card_next {γ : V} {j : ℕ} (p : SeededFrame γ j) :
    Nat.card (Next p) = 2^(finrank K V) - 2^(j+1) := by
  have h := Set.ncard_add_ncard_compl (carried p : Set V)
  have c : Nat.card (carried p) = 2^(j+1) := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod, carried_dim]
  have allV : Nat.card V = 2^(finrank K V) := by rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod]
  change Nat.card (carried p) + Nat.card (Next p) = Nat.card V at h
  omega

private theorem frame_count (γ : V) (hγ : γ ≠ 0) (j : ℕ) :
    Nat.card (SeededFrame γ j) = ∏ i ∈ Finset.range j, (2^(finrank K V)-2^(i+1)) := by
  classical
  induction j with
  | zero =>
    letI : Unique (SeededFrame γ 0) := ⟨⟨seedFrame γ hγ⟩, seed_only hγ⟩
    simp
  | succ j ih =>
    letI : Fintype (SeededFrame γ j) := Fintype.ofFinite _
    rw [Nat.card_congr (splitFrame γ j), Nat.card_sigma, Finset.prod_range_succ, ← ih]
    simp [card_next, Nat.card_eq_fintype_card]

private def excluded (T : Set V) {γ : V} {j : ℕ} (p : SeededFrame γ j) : Set V :=
  Set.range (fun q : T × carried p => q.1.val - q.2.val)

private theorem allowed_count (T : Set V) {γ : V} {j : ℕ} (p : SeededFrame γ j) :
    2^(finrank K V) - T.ncard*2^(j+1) ≤ (excluded T p)ᶜ.ncard := by
  have h := Set.ncard_add_ncard_compl (excluded T p)
  have e : (excluded T p).ncard ≤ Nat.card (T × carried p) :=
    Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
  rw [Nat.card_prod, Nat.card_coe_set_eq, Module.natCard_eq_pow_finrank (K := K) (V := carried p),
    Nat.card_zmod, carried_dim] at e
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V), Nat.card_zmod] at h
  omega

private def cleanExtend {T : Set V} (h0 : 0 ∈ T) {γ : V} {j : ℕ}
    (p : CleanFrame T γ j) (y : {y : V // y ∉ excluded T p.val}) : CleanFrame T γ (j+1) := by
  have outside : y.val ∉ carried p.val := fun h =>
    y.property ⟨⟨⟨0,h0⟩,⟨-y.val,(carried p.val).neg_mem h⟩⟩, by simp⟩
  refine ⟨extendFrame p.val ⟨y.val,outside⟩, ?_⟩
  intro z hzT hz
  change z ∈ Submodule.span K (Set.range (Fin.cons y.val p.val.val)) at hz
  rw [Fin.range_cons, ← Set.singleton_union, Submodule.span_union] at hz
  obtain ⟨b,hb,a,ha,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rcases (by decide : ∀ c : K, c=0 ∨ c=1) c with rfl | rfl
  · simp only [zero_smul,zero_add] at *
    exact p.property _ hzT ha
  · exfalso
    exact y.property ⟨⟨⟨_,hzT⟩,⟨a,ha⟩⟩,by simp⟩

private def cleanExtMap {T : Set V} (h0 : 0 ∈ T) {γ : V} {j : ℕ}
    (p : (f : CleanFrame T γ j) × {y : V // y ∉ excluded T f.val}) : CleanFrame T γ (j+1) :=
  cleanExtend h0 p.1 p.2

omit [Finite V] in
private theorem cleanExtMap_injective {T : Set V} (h0 : 0 ∈ T) (γ : V) (j : ℕ) :
    Injective (cleanExtMap (γ := γ) (j := j) h0) := by
  rintro ⟨p,y⟩ ⟨q,z⟩ h
  have same : (Fin.cons y.val p.val.val : Fin ((j+1)+1) → V) = Fin.cons z.val q.val.val :=
    congrArg (fun f : CleanFrame T γ (j+1) => f.val.val) h
  have pq : p=q := Subtype.ext (Subtype.ext (funext fun i => by simpa using congrFun same i.succ))
  subst q
  have yz : y=z := Subtype.ext (by simpa using congrFun same 0)
  subst z
  rfl

private theorem clean_count (T : Set V) (h0 : 0 ∈ T) (γ : V) (hγ : γ ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, (2^(finrank K V)-T.ncard*2^(i+1))) ≤ Nat.card (CleanFrame T γ j) := by
  classical
  induction j with
  | zero =>
    haveI : Nonempty (CleanFrame T γ 0) := ⟨⟨seedFrame γ hγ, seed_clean T hγ⟩⟩
    rw [Finset.prod_range_zero]
    exact Nat.card_pos
  | succ j ih =>
    letI : Fintype (CleanFrame T γ j) := Fintype.ofFinite _
    have inj := Nat.card_le_card_of_injective _ (cleanExtMap_injective h0 γ j)
    rw [Nat.card_sigma] at inj
    rw [Finset.prod_range_succ]
    refine (Nat.mul_le_mul_right _ ih).trans (le_trans ?_ inj)
    calc
      _ = ∑ _ : CleanFrame T γ j, (2^(finrank K V)-T.ncard*2^(j+1)) := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Finset.sum_le_sum fun p _ => allowed_count T p.val

private abbrev Through (T : Set V) (γ : V) (a : ℕ) :=
  {U : Plane V a // γ ∈ U.val ∧ ∀ z ∈ T, z ∈ U.val → z=0 ∨ z=γ}

private def ambientFrame {a : ℕ} (U : Plane V (a+1)) {γ : V} (hγ : γ ∈ U.val)
    (f : SeededFrame (⟨γ,hγ⟩ : U.val) a) : SeededFrame γ a :=
  ⟨U.val.subtype ∘ f.val, f.property.1.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective),
    congrArg Subtype.val f.property.2⟩

private theorem carried_ambient {a : ℕ} (U : Plane V (a+1)) {γ : V} (hγ : γ ∈ U.val)
    (f : SeededFrame (⟨γ,hγ⟩ : U.val) a) : carried (ambientFrame U hγ f) = U.val := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (f.val i).property)
  · rw [U.property, carried_dim]

private def forgetThrough {T : Set V} {γ : V} {j : ℕ}
    (p : (U : Through T γ (j+1)) × SeededFrame (⟨γ,U.property.1⟩ : U.val.val) j) :
    CleanFrame T γ j :=
  ⟨ambientFrame p.1.val p.1.property.1 p.2, fun _ hT hU =>
    p.1.property.2 _ hT (by rwa [carried_ambient] at hU)⟩

private theorem forgetThrough_bijective (T : Set V) (γ : V) (j : ℕ) :
    Bijective (forgetThrough (T := T) (γ := γ) (j := j)) := by
  constructor
  · rintro ⟨U,p⟩ ⟨Y,q⟩ h
    have span_eq := congrArg (fun c : CleanFrame T γ j => carried c.val) h
    change carried (ambientFrame U.val U.property.1 p) = carried (ambientFrame Y.val Y.property.1 q) at span_eq
    rw [carried_ambient,carried_ambient] at span_eq
    have eq : U=Y := Subtype.ext (Subtype.ext span_eq)
    subst Y
    have pq : p=q := Subtype.ext (funext fun i => Subtype.ext
      (congrArg (fun c : CleanFrame T γ j => c.val.val i) h))
    subst q
    rfl
  · intro p
    let U : Through T γ (j+1) := ⟨⟨carried p.val, carried_dim p.val⟩,carried_seed p.val,p.property⟩
    let f (i : Fin (j+1)) : U.val.val := ⟨p.val.val i, Submodule.subset_span ⟨i,rfl⟩⟩
    have hf : LinearIndependent K f := LinearIndependent.of_comp U.val.val.subtype p.val.property.1
    exact ⟨⟨U,⟨f,hf,Subtype.ext p.val.property.2⟩⟩, rfl⟩

private theorem extensions_count (T : Set V) {γ : V} (hn : γ ≠ 0) (j : ℕ) :
    Nat.card (CleanFrame T γ j) = Nat.card (Through T γ (j+1)) *
      ∏ i ∈ Finset.range j, (2^(j+1) - 2^(i+1)) := by
  classical
  letI : Fintype (Through T γ (j+1)) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective _ (forgetThrough_bijective T γ j)), Nat.card_sigma]
  have c (U : Through T γ (j+1)) : Nat.card (SeededFrame (⟨γ,U.property.1⟩ : U.val.val) j) =
      ∏ i ∈ Finset.range j, (2^(j+1)-2^(i+1)) := by
    rw [frame_count _ (fun eq => hn (congrArg Subtype.val eq)), U.val.property]
  simp [c, Nat.card_eq_fintype_card]

private abbrev Seeds (T : Set V) := ↥(T \ {0})

private def niceOfSeed (T : Set V) (a : ℕ) (p : (γ : Seeds T) × Through T γ.val a) :
    NicePlanes T a :=
  ⟨p.2.val, ⟨p.1.val,p.1.property.1,p.1.property.2,p.2.property.1,p.2.property.2⟩⟩

omit [Finite V] in
private theorem niceOfSeed_bijective (T : Set V) (a : ℕ) : Bijective (niceOfSeed T a) := by
  constructor
  · rintro ⟨g,U⟩ ⟨h,Y⟩ same
    have ueq : U.val = Y.val := congrArg Subtype.val same
    have hg := U.property.2 h.val h.property.1 (by rw [ueq]; exact Y.property.1)
    have eq : h=g := Subtype.ext (hg.resolve_left h.property.2)
    subst h
    have xy : U=Y := Subtype.ext ueq
    subst Y
    rfl
  · rintro ⟨U,γ,hT,hn,hU,only⟩
    exact ⟨⟨⟨γ,hT,hn⟩,⟨U,hU,only⟩⟩, rfl⟩

/-- Frame count with the actual cardinality of T. A nice (j+1)-space contributes
one nonzero distinguished point and exactly the denominator's number of frames. -/
theorem nice_count_mul (T : Set V) (h0 : 0 ∈ T) (j : ℕ) :
    (T.ncard-1) * (∏ i ∈ Finset.range j, (2^(finrank K V)-T.ncard*2^(i+1))) ≤
      Nat.card (NicePlanes T (j+1)) * ∏ i ∈ Finset.range j, (2^(j+1)-2^(i+1)) := by
  classical
  letI : Fintype (Seeds T) := Fintype.ofFinite _
  have hseed : Nat.card (Seeds T) = T.ncard-1 := Set.ncard_diff_singleton_of_mem h0
  have split := Nat.card_congr (Equiv.ofBijective _ (niceOfSeed_bijective T (j+1)))
  rw [Nat.card_sigma] at split
  rw [← split, Finset.sum_mul, ← hseed]
  let term := ∏ i ∈ Finset.range j, (2^(finrank K V)-T.ncard*2^(i+1))
  calc
    _ = ∑ _ : Seeds T, term := by simp [term, Nat.card_eq_fintype_card]
    _ ≤ _ := Finset.sum_le_sum fun γ _ => (clean_count T h0 γ.val γ.property.2 j).trans_eq
      (extensions_count T γ.property.2 j)

/-- The number of ordered bases of a fixed (j+1)-plane with its prescribed
nonzero point first. Reversal transfers the last-coordinate count used above. -/
theorem distinguished_frame_count {j : ℕ} (U : Plane V (j+1)) (γ : U.val) (hn : γ ≠ 0) :
    Nat.card {f : Fin (j+1) → U.val // LinearIndependent K f ∧ f 0 = γ} =
      ∏ i ∈ Finset.range j, (2^(j+1)-2^(i+1)) := by
  let e : {f : Fin (j+1) → U.val // LinearIndependent K f ∧ f 0 = γ} ≃ SeededFrame γ j :=
    { toFun := fun f => ⟨f.val ∘ Fin.revPerm, (linearIndependent_equiv Fin.revPerm).mpr f.property.1,
        by simpa [Fin.revPerm] using f.property.2⟩
      invFun := fun f => ⟨f.val ∘ Fin.revPerm, (linearIndependent_equiv Fin.revPerm).mpr f.property.1,
        by simpa [Fin.revPerm] using f.property.2⟩
      left_inv := fun f => Subtype.ext (funext fun i => by simp [Function.comp, Fin.revPerm])
      right_inv := fun f => Subtype.ext (funext fun i => by simp [Function.comp, Fin.revPerm]) }
  rw [Nat.card_congr e, frame_count _ hn, U.property]

/-- The nice-count estimate of §3 with the paper's two bounds on |T|. The
index i here ranges from zero, so its factor uses i+1 in the paper's indexing. -/
theorem nice_count_nat {T : Set V} {a d k : ℕ} (h0 : 0 ∈ T) (ha : 0 < a)
    (hm : finrank K V = d+1) (low : 2^(d-k) ≤ T.ncard) (high : T.ncard ≤ 2^(d+1-k)) (hkd : k ≤ d) :
    (2^(d-k)-1) * (∏ i ∈ Finset.range (a-1), (2^(d+1) - 2^(d-k+(i+1)+1))) ≤
      Nat.card (NicePlanes T a) * ∏ i ∈ Finset.range (a-1), (2^a-2^(i+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp only [Nat.add_one_sub_one]
  have bound := nice_count_mul T h0 j
  rw [hm] at bound
  refine le_trans (Nat.mul_le_mul (Nat.sub_le_sub_right low 1) ?_) bound
  apply Finset.prod_le_prod'
  intro i _
  apply Nat.sub_le_sub_left
  calc
    T.ncard * 2^(i+1) ≤ 2^(d+1-k)*2^(i+1) := Nat.mul_le_mul_right _ high
    _ = 2^(d-k+(i+1)+1) := by rw [← pow_add]; congr 1; omega

theorem nice_count {T : Set V} {a d k : ℕ} (h0 : 0 ∈ T) (ha : 0 < a)
    (hm : finrank K V = d+1) (low : 2^(d-k) ≤ T.ncard) (high : T.ncard ≤ 2^(d+1-k)) (hkd : k ≤ d) :
    (((2^(d-k)-1) * (∏ i ∈ Finset.range (a-1), (2^(d+1) - 2^(d-k+(i+1)+1))) : ℕ) : ℝ) /
      (∏ i ∈ Finset.range (a-1), (2^a-2^(i+1)) : ℕ) ≤ Nat.card (NicePlanes T a) := by
  have positive : 0 < ∏ i ∈ Finset.range (a-1), (2^a-2^(i+1) : ℕ) := by
    apply Finset.prod_pos
    intro i hi
    have := Finset.mem_range.mp hi
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  apply (div_le_iff₀ (by exact_mod_cast positive)).mpr
  exact_mod_cast nice_count_nat h0 ha hm low high hkd

end AffineStats
