import UniformWitnesses.Basic
import SmallVC.Sunflower
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace UniformWitnesses
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

abbrev Petals := @SmallVC.Petals V _

/-- Erdős–Rado's exact recurrence for a uniform family avoiding r petals. -/
private theorem sunflower_fiber_bound {F : Finset (Finset V)} {k r : ℕ} (uniform : Uniform F k)
    (small : ∀ C, ∀ P ⊆ F, Petals C P → P.card < r)
    (D : Finset V) (l : ℕ) (hl : l+D.card=k) :
    (F.filter (D⊆·)).card ≤ l.factorial*(r-1)^l := by
  let above (C : Finset V) := F.filter (C ⊆ ·)
  have bound (q : ℕ) : ∀ C : Finset V, q+C.card=k → (above C).card ≤ q.factorial*(r-1)^q := by
    induction q with
    | zero =>
      intro C size
      have h : above C ⊆ {C} := by
        intro A ha
        obtain ⟨hf,sub⟩ := mem_filter.mp ha
        exact mem_singleton.mpr (eq_of_subset_of_card_le sub (by rw [uniform _ hf]; omega)).symm
      simpa using card_le_card h
    | succ q ih =>
      intro C size
      let candidates := (above C).powerset.filter (Petals C)
      have emp : ∅ ∈ candidates := by simp [candidates,SmallVC.Petals]
      obtain ⟨P,hP,maxP⟩ := candidates.exists_max_image card ⟨∅,emp⟩
      obtain ⟨sub,hp⟩ := mem_filter.mp hP
      have psub := mem_powerset.mp sub
      have pF : P ⊆ F := psub.trans (filter_subset _ _)
      have cap := small C P pF hp
      let U := P.biUnion (· \ C)
      have ucap : U.card ≤ (r-1)*(q+1) := calc
        _ ≤ ∑ A ∈ P, (A\C).card := card_biUnion_le
        _ = ∑ _ ∈ P, (q+1) := by
          apply sum_congr rfl
          intro A ha
          rw [card_sdiff_of_subset (hp.1 _ ha),uniform A (pF ha)]
          omega
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (q+1) (show P.card≤r-1 by omega)
      have cover : above C ⊆ U.biUnion (fun x => above (insert x C)) := by
        intro A ha
        obtain ⟨hf,ca⟩ := mem_filter.mp ha
        by_contra notmem
        have separate (X) (hx : X ∈ P) : Disjoint (A\C) (X\C) := by
          apply disjoint_left.mpr
          intro z za zx
          apply notmem
          exact mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨X,hx,zx⟩,
            mem_filter.mpr ⟨hf,insert_subset (mem_sdiff.mp za).1 ca⟩⟩
        have absent : A ∉ P := by
          intro h
          have em := disjoint_self.mp (separate A h)
          have eq := (sdiff_eq_empty_iff_subset.mp em).antisymm ca
          have sA := uniform A hf
          rw [eq] at sA
          omega
        have enlarged : insert A P ∈ candidates := by
          refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha psub),?_,?_⟩
          · intro X hx
            rcases mem_insert.mp hx with rfl|hx
            · exact ca
            · exact hp.1 _ hx
          · intro X hx Y hy ne
            rcases mem_insert.mp hx with xeq|hx'
            · subst X
              exact separate Y ((mem_insert.mp hy).resolve_left ne.symm)
            · rcases mem_insert.mp hy with yeq|hy'
              · subst Y
                exact (separate X hx').symm
              · exact hp.2 X hx' Y hy' ne
        have impossible := maxP _ enlarged
        rw [card_insert_of_notMem absent] at impossible
        omega
      calc
        _ ≤ _ := card_le_card cover
        _ ≤ ∑ x ∈ U, (above (insert x C)).card := card_biUnion_le
        _ ≤ ∑ _ ∈ U, q.factorial*(r-1)^q := by
          apply sum_le_sum
          intro x hx
          obtain ⟨A,_,h⟩ := mem_biUnion.mp hx
          exact ih _ (by rw [card_insert_of_notMem (mem_sdiff.mp h).2]; omega)
        _ ≤ (q+1).factorial*(r-1)^(q+1) := by
          simp only [sum_const, nsmul_eq_mul]
          calc
            _ ≤ (r-1)*(q+1)*(q.factorial*(r-1)^q) := Nat.mul_le_mul_right _ ucap
            _ = _ := by rw [Nat.factorial_succ,pow_succ]; ring
  exact bound l D hl

theorem sunflower_bound {F : Finset (Finset V)} {k r : ℕ} (un : Uniform F k)
    (small : ∀ C, ∀ P⊆F,Petals C P → P.card<r) :
    F.card≤k.factorial*(r-1)^k := by
  simpa using sunflower_fiber_bound un small ∅ k (by simp)

/-- Lemma 2.1. A uniform family exceeding k! (r−1)^k contains an r-sunflower. -/
theorem sunflower_of_lt {F : Finset (Finset V)} {k r : ℕ} (un : Uniform F k)
    (big : k.factorial*(r-1)^k < F.card) :
    ∃ C P, P⊆F ∧ P.card=r ∧ Petals C P := by
  by_contra! bad
  apply big.not_ge
  apply sunflower_bound un
  intro C P sub petals
  by_contra! hr
  obtain ⟨Q,hQ,hsize⟩ := exists_subset_card_eq hr
  exact bad C Q (hQ.trans sub) hsize
    ⟨fun _ h => petals.1 _ (hQ h),fun _ h _ h' => petals.2 _ (hQ h) _ (hQ h')⟩

/-- Lemma 2.1 at the printed equality threshold. A matched set of size at least two
is counted strictly more than once in the maximal matching's transversal. -/
theorem lemma2_1 {F : Finset (Finset V)} {k r : ℕ} (hk : 2≤k) (hr : 2≤r) (un : Uniform F k)
    (big : k.factorial*(r-1)^k≤F.card) : ∃ C P, P⊆F ∧ P.card=r ∧ Petals C P := by
  classical
  by_contra! bad
  have small (C : Finset V) (P : Finset (Finset V)) (sub : P⊆F) (petals : Petals C P) :
      P.card<r := by
    by_contra! h
    obtain ⟨Q,hs,sz⟩ := exists_subset_card_eq h
    exact bad C Q (hs.trans sub) sz ⟨fun _ h => petals.1 _ (hs h),
      fun _ h _ h' => petals.2 _ (hs h) _ (hs h')⟩
  let candidates := F.powerset.filter (Petals ∅)
  have h0 : ∅∈candidates := by simp [candidates,SmallVC.Petals]
  obtain ⟨P,hP,maxP⟩ := candidates.exists_max_image card ⟨∅,h0⟩
  obtain ⟨sub,petals⟩ := mem_filter.mp hP
  have subF := mem_powerset.mp sub
  have pc := small ∅ P subF petals
  let U := P.biUnion id
  have cover (A : Finset V) (hA : A∈F) : (A∩U).Nonempty := by
    by_contra! emp
    have sep (D) (hD : D∈P) : Disjoint A D := by
      apply disjoint_left.mpr
      intro x hx hd
      have : x∈A∩U := mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨D,hD,hd⟩⟩
      simp [emp] at this
    have absent : A∉P := by
      intro ha
      have es := disjoint_self.mp (sep A ha)
      have size := un A hA
      change A=∅ at es
      rw [es,card_empty] at size
      omega
    have enlarge : insert A P∈candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hA subF),fun _ _ => empty_subset _,?_⟩
      intro X hx Y hy ne
      rcases mem_insert.mp hx with ex|hXP
      · subst X; simpa using sep Y ((mem_insert.mp hy).resolve_left ne.symm)
      · rcases mem_insert.mp hy with ey|hYP
        · subst Y; simpa using (sep X hXP).symm
        · exact petals.2 X hXP Y hYP ne
    have e := maxP _ enlarge
    rw [card_insert_of_notMem absent] at e
    omega
  have fc : F.Nonempty := card_pos.mp (lt_of_lt_of_le
    (Nat.mul_pos (Nat.factorial_pos k) (Nat.pow_pos (by omega : 0<r-1))) big)
  obtain ⟨A,ha⟩ := fc
  obtain ⟨v,hv⟩ := cover A ha
  obtain ⟨D,hD,_⟩ := mem_biUnion.mp (mem_inter.mp hv).2
  have allD : D⊆U := fun _ h => mem_biUnion.mpr ⟨D,hD,h⟩
  have strict : F.card < ∑ X∈F,(X∩U).card := by
    rw [F.card_eq_sum_ones]
    apply sum_lt_sum (fun X hX => card_pos.mpr (cover X hX))
    exact ⟨D,subF hD,by rw [inter_eq_left.mpr allD,un _ (subF hD)]; omega⟩
  have doubleCount : ∑ X∈F,(X∩U).card = ∑ v∈U,(F.filter ({v}⊆·)).card := by
    have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=F) (t:=U)
      (fun (X : Finset V) (v : V) => v∈X)
    simpa [bipartiteAbove,bipartiteBelow,filter_mem_eq_inter,inter_comm] using he
  have ucard : U.card≤(r-1)*k := calc
    _ ≤ ∑ A∈P,A.card := card_biUnion_le
    _ = P.card*k := sum_const_nat fun A ha => un A (subF ha)
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have limit : ∑ v∈U,(F.filter ({v}⊆·)).card ≤ (q+1).factorial*(r-1)^(q+1) := calc
    _ ≤ ∑ _v∈U,q.factorial*(r-1)^q := sum_le_sum fun v _ =>
      sunflower_fiber_bound un small {v} q (by simp)
    _ ≤ ((r-1)*(q+1))*(q.factorial*(r-1)^q) := by simpa using Nat.mul_le_mul_right _ ucard
    _ = _ := by rw [Nat.factorial_succ,pow_succ]; ring
  exact (strict.trans_le (doubleCount ▸ limit)).not_ge big

end
end UniformWitnesses
