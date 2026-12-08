import EdgeInducibility.DirectedPaths
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field

namespace EdgeInducibility.DAG
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Relative to the topological order, keep each arc and reverse each missing pair.
The two positive-score patterns in Appendix A become precisely the cyclic triples. -/
def tournament (D : DAG V) (r : V ↪ ℕ) (x y : V) : Prop :=
  (r x<r y ∧ D.edge x y) ∨ (r y<r x ∧ ¬D.edge y x)

variable (R : V→V→Prop)

private def out (v : V) := univ.filter (R v)

private theorem sum_degrees (asym : ∀x y,R x y→¬R y x) (full : ∀x y,x≠y→R x y ∨ R y x) :
    ∑v,(out R v).card=(Fintype.card V).choose 2 := by
  let pairs := (univ : Finset V).powersetCard 2
  let f (x : Σ v : V, ↥(out R v)) : pairs :=
    ⟨{x.1,x.2.val},mem_powersetCard.mpr ⟨subset_univ _,by
      have arc := (mem_filter.mp x.2.prop).2
      have diff : x.1≠x.2.val := by intro eq; exact asym _ _ arc (by simpa only [eq] using arc)
      simp [diff]⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,⟨y,h⟩⟩ ⟨v,⟨w,h'⟩⟩ eq
      have S : ({x,y}:Finset V)={v,w} := congrArg Subtype.val eq
      have hx := Finset.ext_iff.mp S x
      have hy := Finset.ext_iff.mp S y
      have hv := Finset.ext_iff.mp S v
      have hw := Finset.ext_iff.mp S w
      have e := (mem_filter.mp h).2
      have e' := (mem_filter.mp h').2
      simp only [mem_insert,mem_singleton] at hx hy hv hw
      obtain ⟨rfl,rfl⟩ : x=v ∧ y=w := by grind
      rfl
    · rintro ⟨S,hS⟩
      obtain ⟨x,y,ne,h⟩ := card_eq_two.mp (mem_powersetCard.mp hS).2
      rcases full x y ne with he|he
      · exact ⟨⟨x,⟨y,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩,Subtype.ext h.symm⟩
      · refine ⟨⟨y,⟨x,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩,Subtype.ext ?_⟩
        change ({y,x}:Finset V)=S
        rw [h]
        ext z
        simp [or_comm]
  simpa only [Fintype.card_sigma,Fintype.card_coe,pairs,card_powersetCard,card_univ] using
    Fintype.card_congr (Equiv.ofBijective f bij)

private abbrev OutPairs (R : V→V→Prop) := Σ x : V, ↥((out R x).powersetCard 2)

private theorem count_triples (asym : ∀x y,R x y→¬R y x) (S : Finset (Finset V))
    (size : ∀T∈S,T.card=3) (cycle : ∀T∈S,∀x∈T,∃y∈T,R y x) :
    S.card+∑x,(out R x).card.choose 2 ≤(Fintype.card V).choose 3 := by
  let groups (p : OutPairs R) := insert p.1 p.2.val
  have arcs (t : OutPairs R) {v} (h : v∈t.2.val) : R t.1 v :=
    (mem_filter.mp ((mem_powersetCard.mp t.2.prop).1 h)).2
  have fresh (t : OutPairs R) : t.1∉t.2.val := fun h=>asym _ _ (arcs t h) (arcs t h)
  have root (t : OutPairs R) {v} (mem : v∈groups t) : ¬R v t.1 := by
    rcases mem_insert.mp mem with rfl|other
    · exact fun h=>asym _ _ h h
    · exact asym _ _ (arcs t other)
  have unique : Function.Injective groups := by
    rintro ⟨x,A⟩ ⟨y,B⟩ h
    have hx : x∈groups ⟨y,B⟩ := h ▸ mem_insert_self _ _
    have hy : y∈groups ⟨x,A⟩ := h.symm ▸ mem_insert_self _ _
    have xy : x=y := by
      by_contra ne
      exact root _ hy (arcs ⟨y,B⟩ ((mem_insert.mp hx).resolve_left ne))
    subst y
    have same := congrArg (fun T=>T.erase x) h
    simp only [groups,erase_insert (fresh ⟨x,A⟩),erase_insert (fresh ⟨x,B⟩)] at same
    exact congrArg (Sigma.mk x) (Subtype.ext same)
  have no (a : S) (t : OutPairs R) : a.val≠groups t := by
    intro e
    have hx : t.1∈a.val := e.symm ▸ mem_insert_self _ _
    obtain ⟨y,hy,ey⟩ := cycle a.val a.prop _ hx
    exact root t (e ▸ hy) ey
  let f : S ⊕ OutPairs R → ↥((univ : Finset V).powersetCard 3) := Sum.elim
    (fun a=>⟨a.val,mem_powersetCard.mpr ⟨subset_univ _,size _ a.prop⟩⟩)
    (fun t=>⟨groups t,mem_powersetCard.mpr ⟨subset_univ _,by
      change (insert t.1 t.2.val).card=3
      rw [card_insert_of_notMem (fresh t),(mem_powersetCard.mp t.2.prop).2]⟩⟩)
  have injective : Function.Injective f := by
    rintro (a|t) (b|u) h <;> have e := congrArg Subtype.val h
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (no _ _ e).elim
    · exact (no _ _ e.symm).elim
    · exact congrArg Sum.inr (unique e)
  simpa only [OutPairs,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe,card_powersetCard,card_univ]
    using Fintype.card_le_of_injective f injective

/-- Twice the signed cyclic-triple indicator in the Appendix. In order,
the three bits record the short, short and long pairs. -/
def tripleScore (a b c : Bool) : ℤ :=
  (if a≠c then 1 else 0) - (if a≠b then 1 else 0) + (if c≠b then 1 else 0)

theorem score_indicator (a b c : Bool) :
    tripleScore a b c = if a=b ∧ a≠c then 2 else 0 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem cast_three (n : ℕ) : 6*(n.choose 3:ℝ)=(n:ℝ)*(n-1)*(n-2) := by
  by_cases hn : 2≤n
  · have e := congrArg (fun k : ℕ=>(k:ℝ)) (Nat.choose_succ_right_eq n 2)
    simp only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_ofNat,Nat.cast_choose_two] at e
    push_cast at e
    linarith
  · have : n=0 ∨ n=1 := by omega
    rcases this with rfl|rfl <;> norm_num [Nat.choose]

/-- The topological-order argument in Appendix A. The signed score counts
the two cyclic configurations in the tournament obtained by reversing nonedges. -/
theorem finite_path_upper (D : DAG V) : 24*(D.pathSets.card:ℝ) ≤ (Fintype.card V:ℝ)^3-Fintype.card V := by
  obtain ⟨r,up⟩ := LocalGraph.exists_directed_order D.acyclic
  let T := D.tournament r
  have asym (x y) : T x y→¬T y x := by intro e f; dsimp [T,tournament] at e f; rcases e with h|h <;> rcases f with j|j <;> first | exact h.2 j.2 | exact j.2 h.2 | exact Nat.lt_asymm h.1 j.1
  have full (x y) (ne : x≠y) : T x y ∨ T y x := by
    have h := r.injective.ne ne
    unfold T tournament
    rcases lt_or_gt_of_ne h with lt|lt <;> tauto
  have size (A) (h : A∈D.pathSets) : A.card=3 := by
    rw [←D.local_paths] at h
    exact (mem_powersetCard.mp (mem_filter.mp h).1).2
  have cyc (A) (h : A∈D.pathSets) (x) (mem : x∈A) : ∃ y∈A,T y x := by
    obtain ⟨u,c,v,rfl,uc,cv,uv⟩ := (mem_filter.mp h).2
    have e1 : T u c := Or.inl ⟨up _ _ uc,uc⟩
    have e2 : T c v := Or.inl ⟨up _ _ cv,cv⟩
    have e3 : T v u := Or.inr ⟨(up _ _ uc).trans (up _ _ cv),uv⟩
    simp only [mem_insert,mem_singleton] at mem ⊢
    rcases mem with rfl|rfl|rfl <;> grind
  have capacity := count_triples T asym D.pathSets size cyc
  have degrees := sum_degrees T asym full
  let n : ℝ := Fintype.card V
  let d (x : V) : ℝ := (out T x).card
  have degree_sum : ∑v,d v=n*(n-1)/2 := by
    dsimp only [d,n]
    rw [←Nat.cast_sum,degrees,Nat.cast_choose_two]
  have count : (D.pathSets.card:ℝ)+∑v,((out T v).card.choose 2:ℝ) ≤ ((Fintype.card V).choose 3:ℝ) := by exact_mod_cast capacity
  have square (v) : 4*(n-2)*d v-(n-1)^2 ≤ 8*((out T v).card.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    change _≤8*(d v*(d v-1)/2)
    nlinarith [sq_nonneg (2*d v-(n-1))]
  have total := sum_le_sum (s:=univ) (fun v _=>square v)
  simp only [sum_sub_distrib,←mul_sum,degree_sum,sum_const,card_univ,nsmul_eq_mul] at total
  have three := cast_three (Fintype.card V)
  change 6*_ = n*(n-1)*(n-2) at three
  change _-n*(n-1)^2≤_ at total
  change _≤n^3-n
  linarith [show n*(n-1)*(n-2)*4-(4*(n-2)*(n*(n-1)/2)-n*(n-1)^2)*3=n^3-n by ring]

end
end EdgeInducibility.DAG
