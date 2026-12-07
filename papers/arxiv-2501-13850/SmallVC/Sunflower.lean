import SmallVC.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SmallVC
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

/-- The members contain C and their parts outside C are pairwise disjoint. -/
def Petals (C : Finset α) (P : Finset (Finset α)) : Prop :=
  (∀ A ∈ P, C ⊆ A) ∧ ∀ A ∈ P, ∀ X ∈ P, A ≠ X → Disjoint (A \ C) (X \ C)

private theorem petal_inter {C : Finset α} {P : Finset (Finset α)} (h : Petals C P)
    {A X : Finset α} (hA : A ∈ P) (hX : X ∈ P) (ne : A ≠ X) : A ∩ X = C := by
  apply Subset.antisymm _ (subset_inter (h.1 _ hA) (h.1 _ hX))
  intro z hz
  by_contra outside
  have d := h.2 _ hA _ hX ne
  exact disjoint_left.mp d (mem_sdiff.mpr ⟨(mem_inter.mp hz).1,outside⟩)
    (mem_sdiff.mpr ⟨(mem_inter.mp hz).2,outside⟩)

private theorem petal_hits {C T : Finset α} {P : Finset (Finset α)} (hp : Petals C P)
    (hit : ∀ A ∈ P, ∃ x ∈ T, x ∈ A \ C) : P.card ≤ T.card := by
  let f (a : P) : T := ⟨(hit _ a.2).choose,(hit _ a.2).choose_spec.1⟩
  apply card_le_card_of_injective (f := f)
  intro a b eq
  apply Subtype.ext
  by_contra ne
  have ha : (f a).val ∈ a.val \ C := (hit _ a.2).choose_spec.2
  have hb : (f b).val ∈ b.val \ C := (hit _ b.2).choose_spec.2
  exact disjoint_left.mp (hp.2 _ a.2 _ b.2 ne) ha (eq ▸ hb)

private theorem common_witness_no_sunflower {F : Finset (Finset α)} {d : ℕ}
    {B : Finset α → Finset α} (uniform : Uniform F (d+1))
    (largest : ∀ A ∈ F, LargestMissing F A (B A))
    (W C : Finset α) (P : Finset (Finset α))
    (same : P ⊆ F.filter (fun X => B X = W)) (hp : Petals C P) :
    P.card < d+3 := by
  by_contra! big
  have pos : 0 < P.card := by omega
  obtain ⟨A,ha⟩ := card_pos.mp pos
  have ae := card_erase_of_mem ha
  have pos' : 0 < (P.erase A).card := by omega
  obtain ⟨X,hx'⟩ := card_pos.mp pos'
  obtain ⟨ne,hx⟩ := mem_erase.mp hx'
  have memF (D) (hD : D ∈ P) := (mem_filter.mp (same hD)).1
  have wit (D) (hD : D ∈ P) : LargestMissing F D W :=
    (mem_filter.mp (same hD)).2 ▸ largest D (memF D hD)
  have inter := petal_inter hp ha hx ne.symm
  have wsub : W ⊆ C := inter ▸ subset_inter (wit A ha).1.1 (wit X hx).1.1
  have pnon : (A \ C).Nonempty := by
    by_contra! emp
    have hAC : A ⊆ C := sdiff_eq_empty_iff_subset.mp emp
    exact ne.symm (eq_of_subset_of_card_le (hAC.trans (hp.1 _ hx))
      (by rw [uniform _ (memF A ha),uniform _ (memF X hx)]))
  let D := W ∪ (A \ C)
  have subD : D ⊆ A := union_subset (wit A ha).1.1 sdiff_subset
  have more : W.card < D.card := by
    apply card_lt_card (ssubset_of_subset_of_ne subset_union_left ?_)
    obtain ⟨t,ht⟩ := pnon
    intro eq
    have htD : t ∈ D := mem_union_right _ ht
    exact (mem_sdiff.mp ht).2 (wsub (eq.symm ▸ htD))
  obtain ⟨Y,hy,e⟩ : ∃ Y ∈ F, A ∩ Y = D := by
    by_contra! unrealized
    exact more.not_ge ((wit A ha).2 D ⟨subD,unrealized⟩)
  have hCY : C ∩ Y = W := by
    ext x
    constructor
    · intro h
      have m := mem_inter.mp h
      have hxD : x ∈ D := e ▸ mem_inter.mpr ⟨hp.1 _ ha m.1,m.2⟩
      exact (mem_union.mp hxD).resolve_right fun h => (mem_sdiff.mp h).2 m.1
    · intro h
      have hxD : x ∈ D := mem_union_left _ h
      exact mem_inter.mpr ⟨wsub h,(mem_inter.mp (e.symm ▸ hxD)).2⟩
  have meets (Z) (hz : Z ∈ P.erase A) : ∃ x ∈ Y, x ∈ Z \ C := by
    by_contra! miss
    have hZ := (mem_erase.mp hz).2
    apply (wit Z hZ).1.2 Y hy
    rw [← hCY]
    ext x
    constructor
    · intro h
      obtain ⟨hz,hy⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨of_not_not (fun h => miss x hy (mem_sdiff.mpr ⟨hz,h⟩)),hy⟩
    · exact fun h => mem_inter.mpr ⟨hp.1 _ hZ (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  have smaller : Petals C (P.erase A) :=
    ⟨fun Z hz => hp.1 Z (mem_of_mem_erase hz),
     fun Z hz Z' hz' => hp.2 Z (mem_of_mem_erase hz) Z' (mem_of_mem_erase hz')⟩
  have h := petal_hits smaller meets
  rw [uniform _ hy] at h
  omega

/-- Fixed-uniformity sunflower estimate. A largest family of disjoint petals
is a transversal for all petals. Count the extensions of the core through
each vertex of this transversal and induct on the remaining size. -/
private theorem sunflower_bound {F : Finset (Finset α)} {k r : ℕ} (uniform : Uniform F k)
    (small : ∀ C, ∀ P ⊆ F, Petals C P → P.card < r) :
    F.card ≤ (r*k+1)^k := by
  let above (C : Finset α) := F.filter (C ⊆ ·)
  have bound (q : ℕ) : ∀ C : Finset α, q+C.card=k → (above C).card ≤ (r*k+1)^q := by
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
      have emp : ∅ ∈ candidates := by simp [candidates,Petals]
      obtain ⟨P,hP,maxP⟩ := candidates.exists_max_image card ⟨∅,emp⟩
      obtain ⟨sub,hp⟩ := mem_filter.mp hP
      have psub := mem_powerset.mp sub
      have pF : P ⊆ F := psub.trans (filter_subset _ _)
      have cap := small C P pF hp
      let U := P.biUnion (· \ C)
      have ucap : U.card ≤ r*k := calc
        _ ≤ ∑ A ∈ P, (A\C).card := card_biUnion_le
        _ ≤ ∑ _ ∈ P, k := sum_le_sum fun A hA =>
          (card_le_card sdiff_subset).trans (uniform A (pF hA)).le
        _ ≤ _ := by simpa using Nat.mul_le_mul_right k cap.le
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
        _ ≤ ∑ _ ∈ U, (r*k+1)^q := by
          apply sum_le_sum
          intro x hx
          obtain ⟨A,_,h⟩ := mem_biUnion.mp hx
          exact ih _ (by rw [card_insert_of_notMem (mem_sdiff.mp h).2]; omega)
        _ ≤ (r*k+1)^q.succ := by
          simpa [pow_succ,Nat.mul_comm] using
            Nat.mul_le_mul_right ((r*k+1)^q) (ucap.trans (Nat.le_succ _))
  simpa [above] using bound k ∅ (by simp)

/-- Claim 3.2. Every fiber of the choice of largest missing traces has
size bounded by a constant depending only on d. -/
theorem claim3_2 {F : Finset (Finset α)} {B : Finset α → Finset α} {d : ℕ}
    (uniform : Uniform F (d+1)) (largest : ∀ A ∈ F, LargestMissing F A (B A))
    (W : Finset α) :
    (F.filter (fun A => B A=W)).card ≤ ((d+3)*(d+1)+1)^(d+1) := by
  apply sunflower_bound (fun A hA => uniform A (mem_filter.mp hA).1)
  intro C P hp flower
  exact common_witness_no_sunflower uniform largest W C P hp flower

/-- Summing the fiber bound over any family of possible traces. -/
theorem witness_count {F T : Finset (Finset α)} {B : Finset α → Finset α} {M : ℕ}
    (bound : ∀ W, (F.filter (fun A => B A = W)).card ≤ M) :
    (F.filter (fun A => B A ∈ T)).card ≤ T.card*M := by
  let G := F.filter (fun A => B A ∈ T)
  have maps : (G : Set (Finset α)).MapsTo B T := fun A hA => (mem_filter.mp hA).2
  calc
    G.card = _ := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _ ∈ T, M := by
      apply sum_le_sum
      intro W _
      exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (bound W)
    _ = _ := by simp

theorem claim3_2_sizes [Fintype α] {F : Finset (Finset α)} {B : Finset α → Finset α} {d : ℕ}
    (uniform : Uniform F (d+1)) (largest : ∀ A ∈ F, LargestMissing F A (B A)) (s : ℕ) :
    (F.filter (fun A => (B A).card=s)).card ≤
      (Fintype.card α).choose s * (((d+3)*(d+1)+1)^(d+1)) := by
  simpa using witness_count (T := (univ : Finset α).powersetCard s) (claim3_2 uniform largest)

end
end SmallVC
