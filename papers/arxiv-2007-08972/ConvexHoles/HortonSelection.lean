import ConvexHoles.BinaryNet
import Mathlib.Data.Finset.Max

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

namespace Prefix

def child (p : Prefix) (b : Bool) : Prefix :=
  ⟨p.len+1,⟨2*p.addr.val+b.toNat,by
    have h := p.addr.isLt
    rw [pow_succ]
    cases b <;> simp_all <;> omega⟩⟩

@[simp] theorem parent_child (p : Prefix) (b : Bool) : (p.child b).parent=p := by
  cases p with
  | mk k a =>
    cases b <;> simp [child,parent,ofWord]
    apply Fin.ext
    dsimp
    omega

theorem child_cases {m : ℕ} {p : Prefix} {x : BinaryWord m} (h : p.Matches x) (lt : p.len<m) :
    (p.child false).Matches x ∨ (p.child true).Matches x := by
  have div : x.val / 2^(m-(p.len+1)) / 2=p.addr.val := by
    rw [Nat.div_div_eq_div_mul,← pow_succ,show m-(p.len+1)+1=m-p.len by omega]
    exact h.2
  change (p.len+1≤m ∧ x.val / 2^(m-(p.len+1))=2*p.addr.val+0) ∨
    (p.len+1≤m ∧ x.val / 2^(m-(p.len+1))=2*p.addr.val+1)
  omega

theorem matches_trans {m : ℕ} {p q : Prefix} {x : BinaryWord m}
    (small : p.Matches q.addr) (big : q.Matches x) : p.Matches x := by
  refine ⟨small.1.trans big.1,?_⟩
  have short := Prefix.shorten big p.len small.1
  exact short.2.trans small.2

theorem matches_unique {m : ℕ} {p q : Prefix} {x : BinaryWord m} (h : p.Matches x)
    (j : q.Matches x) (e : p.len=q.len) : p=q := by
  cases p with
  | mk a v =>
    cases q with
    | mk b w =>
      change a=b at e
      subst b
      congr 1
      exact Fin.ext (h.2.symm.trans j.2)

end Prefix

private theorem matches_self (p : Prefix) : p.Matches p.addr := by simp [Prefix.Matches]

private theorem matches_child (p : Prefix) (b : Bool) : p.Matches (p.child b).addr := by
  simpa using Prefix.matches_parent (matches_self (p.child b))

/-- Descend along a common branch until both children occur. Coordinate
injectivity prevents descent from reaching a full word with two points. -/
private theorem split_after {D m : ℕ} (i : Fin D) (U : Finset (BinaryPoint D m))
    (inj : CoordinateInjective U) (many : 1<U.card) (p : Prefix)
    (all : ∀ u∈U, p.Matches (u i)) :
    ∃ b : Prefix, p.Matches b.addr ∧ (∀ u∈U, b.Matches (u i)) ∧
      (∀ bit : Bool, ∃ u∈U, (b.child bit).Matches (u i)) := by
  have short : p.len<m := by
    obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp many
    obtain ⟨le,xv⟩ := all x hx
    have yv := (all y hy).2
    by_contra! large
    rw [Nat.sub_eq_zero_of_le large,pow_zero,Nat.div_one] at xv yv
    exact ne (inj i hx hy (Fin.ext (xv.trans yv.symm)))
  by_cases deeper : ∃ a : Bool, ∀ u∈U, (p.child a).Matches (u i)
  · obtain ⟨a,ha⟩ := deeper
    obtain ⟨b,ext,common,children⟩ := split_after i U inj many (p.child a) ha
    exact ⟨b,Prefix.matches_trans (matches_child p a) ext,common,children⟩
  · refine ⟨p,matches_self _,all,?_⟩
    intro a
    have opp : ¬∀ u∈U, (p.child (!a)).Matches (u i) := fun h => deeper ⟨!a,h⟩
    push_neg at opp
    obtain ⟨u,hu,bad⟩ := opp
    refine ⟨u,hu,?_⟩
    have bits := Prefix.child_cases (all u hu) short
    cases a <;> simp only [Bool.not_false,Bool.not_true] at bad <;> tauto
termination_by m-p.len
decreasing_by change m-(p.len+1)<m-p.len; omega

/-- Two successive genuine binary splits in one coordinate. The majority
branch of the outer split contains S. Its inner split supplies the two
groups appearing in the application of Lemma 8. -/
structure HortonFork {D m : ℕ} (i : Fin D) (S U : Finset (BinaryPoint D m)) where
  base : Prefix
  core : Prefix
  branch : Bool
  sub : S⊆U
  nested : (base.child branch).Matches core.addr
  common : ∀ u∈S, core.Matches (u i)
  inner : ∃ z∈S, (core.child branch).Matches (z i)
  outer : ∃ w∈U, (base.child (!branch)).Matches (w i)

/-- One pruning step retains at least half the points and records the
opposite-branch witnesses of both longest common prefixes. -/
theorem horton_prune {D m : ℕ} (i : Fin D) (U : Finset (BinaryPoint D m))
    (inj : CoordinateInjective U) (many : 2<U.card) :
    ∃ S : Finset (BinaryPoint D m), U.card≤2*S.card ∧ Nonempty (HortonFork i S U) := by
  obtain ⟨p,_,common,children⟩ := split_after i U inj (by omega) Prefix.empty (by simp)
  let V (b : Bool) := U.filter fun x => (p.child b).Matches (x i)
  have covers : V false∪V true=U := by
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with a|b
      · exact (mem_filter.mp a).1
      · exact (mem_filter.mp b).1
    · intro hx
      obtain ⟨u,hu,match_⟩ := children false
      have short : p.len<m := (match_.1 : p.len+1≤m)
      rcases Prefix.child_cases (common x hx) short with l|r
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,l⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,r⟩)
  have count := card_union_le (V false) (V true)
  rw [covers] at count
  obtain ⟨a,major⟩ : ∃ a, U.card≤2*(V a).card := by
    by_cases left : (V true).card≤(V false).card
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  have sub := filter_subset (fun x => (p.child a).Matches (x i)) U
  obtain ⟨c,nested,common',hit⟩ := split_after i (V a) (fun j => (inj j).mono sub)
    (by omega) (p.child a) (fun _ hx => (mem_filter.mp hx).2)
  exact ⟨V a,major,⟨⟨p,c,a,sub,nested,common',hit a,children (!a)⟩⟩⟩

/-- The first coordinate provides a strict interval. Each subsequent
coordinate lifts projected interior through the two splits of Lemma 8. -/
structure HortonLift {d m : ℕ}
    (Inside : ℕ → BinaryPoint (d+1) m → Finset (BinaryPoint (d+1) m) → Prop) : Prop where
  base : ∀ {S y x z}, x∈S → z∈S → x 0 < y 0 → y 0 < z 0 → Inside 0 y S
  step : ∀ (i : Fin d) {S U} (cut : HortonFork i.succ S U) {y},
    (cut.core.child (!cut.branch)).Matches (y i.succ) → Inside i.val y S → Inside (i.val+1) y U

private theorem horton_select {d m q : ℕ} (qp : 0<q)
    {Inside : ℕ → BinaryPoint (d+1) m → Finset (BinaryPoint (d+1) m) → Prop}
    (chart : HortonLift Inside) {Y : Finset (BinaryPoint (d+1) m)} (inj : CoordinateInjective Y)
    (k : ℕ) (limit : k≤d) (U : Finset (BinaryPoint (d+1) m)) (within : U⊆Y)
    (large : 2^k*q<U.card) :
    ∃ Z ⊆ U, Z.card=q+1 ∧ ∃ a : Fin k → Prefix,
      (∀ z∈Z, ∀ i, (a i).parent.Matches (z (Fin.castLE limit i).succ)) ∧
      (∀ y, (∀ i, (a i).Matches (y (Fin.castLE limit i).succ)) →
        ∀ x∈Z, ∀ z∈Z, x 0<y 0 → y 0<z 0 → Inside k y U) := by
  induction k generalizing U with
  | zero =>
    simp only [pow_zero,one_mul] at large
    obtain ⟨Z,sub,sz⟩ := exists_subset_card_eq (show q+1≤U.card by omega)
    refine ⟨Z,sub,sz,Fin.elim0,fun _ _ i => i.elim0,?_⟩
    exact fun _ _ _ hx _ hz lo hi => chart.base (sub hx) (sub hz) lo hi
  | succ k ih =>
    let j : Fin d := ⟨k,limit⟩
    have room : 2^k*q>0 := Nat.mul_pos (by positivity) qp
    rw [pow_succ, Nat.mul_right_comm] at large
    obtain ⟨S,half,⟨cut⟩⟩ := horton_prune j.succ U (fun i => (inj i).mono within) (by omega)
    have below : k≤d := by omega
    obtain ⟨Z,sub,sz,a,parents,lift⟩ := ih below S (cut.sub.trans within) (by omega)
    let target := cut.core.child (!cut.branch)
    have lastIndex : (Fin.castLE limit (Fin.last k)).succ=j.succ := Fin.ext rfl
    refine ⟨Z,sub.trans cut.sub,sz,Fin.snoc a target,?_,?_⟩
    · intro z hz i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simpa [target,lastIndex] using cut.common z (sub hz)
      · simpa using parents z hz l
    · intro y bits x hx z hz lo hi
      apply chart.step j cut
      · simpa [target,lastIndex] using bits (Fin.last k)
      · apply lift y (fun l => ?_) x hx z hz lo hi
        simpa using bits l.castSucc

/-- The nested-prefix argument of Theorem 11 gives interior for every
subset larger than 2^d q, in ambient dimension d+1. -/
theorem good_interior {d m q : ℕ} (qp : 0<q) {Y U : Finset (BinaryPoint (d+1) m)}
    (good : IsGood Y q) (within : U⊆Y) (large : 2^d*q<U.card)
    {Inside : ℕ → BinaryPoint (d+1) m → Finset (BinaryPoint (d+1) m) → Prop}
    (chart : HortonLift Inside) : ∃ y∈Y, Inside d y U := by
  obtain ⟨Z,sub,sz,a,parents,lift⟩ := horton_select qp chart good.1 d le_rfl U within large
  obtain ⟨y,hy,match_,x,hx,z,hz,lo,hi⟩ := good.2 a Z (sub.trans within) sz parents
  exact ⟨y,hy,lift y match_ x hx z hz lo hi⟩

end
end ConvexHoles
