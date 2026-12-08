import TightJoints.SetTheory.PartialBound
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions Finset
open scoped Classical
noncomputable section

private theorem union_lower {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (f : α→Finset β) (r : ℕ) (un : ∀a∈B,(f a).card=r)
    (one : ∀a∈B,∀b∈B,a≠b → ((f a)∩(f b)).card≤1) :
    B.card*r≤(B.biUnion f).card+B.card.choose 2 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    have ind := ih (fun b hb => un b (mem_insert_of_mem hb))
      (fun b hb c hc => one b (mem_insert_of_mem hb) c (mem_insert_of_mem hc))
    have upper : ((f a)∩B.biUnion f).card ≤ B.card := by
      rw [inter_biUnion]
      apply card_biUnion_le.trans
      calc
        (∑ b ∈ B, ((f a)∩f b).card) ≤ ∑_b∈B,1 := sum_le_sum (fun b hb =>
          one _ (mem_insert_self ..) _ (mem_insert_of_mem hb) (fun e => ha (e ▸ hb)))
        _ = _ := by simp
    have c := card_union_add_card_inter (f a) (B.biUnion f)
    rw [un a (mem_insert_self ..)] at c
    rw [card_insert_of_notMem ha,biUnion_insert,Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_mul,one_mul]
    change B.card*r+r ≤ (f a∪B.biUnion f).card+(B.card+B.card.choose 2)
    omega

private theorem facet_one {P Q : Finset ℕ} (p : P.card=4) (q : Q.card=4) (diff : P≠Q) :
    ((P.powersetCard 3)∩(Q.powersetCard 3)).card≤1 := by
  have lt : (P∩Q).card<4 := by
    have hp := card_le_card (inter_subset_left (s₁:=P) (s₂:=Q))
    by_contra! n
    exact diff ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  apply card_le_one_iff.mpr
  intro E F he hf
  have qual {T : Finset ℕ} (h : T∈P.powersetCard 3∩Q.powersetCard 3) : T=P∩Q := by
    obtain ⟨inP,inQ⟩ := mem_inter.mp h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp inP
    exact eq_of_subset_of_card_le (subset_inter sub (mem_powersetCard.mp inQ).1) (by omega)
  exact (qual he).trans (qual hf).symm

/-- The specific Kruskal–Katona value used in the six-set comparison. A
vertex has degree between one and four. Count the facets containing and
avoiding it separately; any two distinct four-sets have at most one common facet. -/
private theorem thirteen {A H : Finset (Finset ℕ)} (c : Certificate 4 6 0 A H) : 13≤H.card := by
  let U := A.biUnion id
  have support (P : Finset ℕ) (h : P∈A) : P⊆U := fun _ hx => mem_biUnion.mpr ⟨P,h,hx⟩
  have large : 6≤U.card := by
    have sub : A ⊆ U.powersetCard 4 := fun P h => mem_powersetCard.mpr ⟨support P h,c.uniform_top P h⟩
    have bound := card_le_card sub
    rw [c.top_size,card_powersetCard] at bound
    by_contra! lt
    have := Nat.choose_le_choose 4 (show U.card≤5 by omega)
    norm_num at this; omega
  obtain ⟨v,hv,small⟩ : ∃v∈U,(A.filter (fun P => v∈P)).card≤4 := by
    by_contra! h
    have count := card_nsmul_le_card_nsmul (R:=ℕ) (s:=U) (t:=A) (fun v P => v∈P)
      (m:=(5:ℕ)) (n:=4) (fun v hv => h v hv) (fun P hP => by
        have eq : U.bipartiteBelow (fun v P => v∈P) P=P := by
          ext x; exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨support P hP hx,hx⟩⟩
        simp [eq,c.uniform_top P hP])
    simp [c.top_size] at count
    omega
  have positive : 0<(A.filter (fun P => v∈P)).card := by
    obtain ⟨P,hP,hv⟩ := mem_biUnion.mp hv
    exact card_pos.mpr ⟨P,mem_filter.mpr ⟨hP,hv⟩⟩
  have allFacets (P : Finset ℕ) (hP : P∈A) : P.powersetCard 3 ⊆ H := by
    have inc := c.available P hP
    have sub : H.filter (fun E => E⊆P)⊆P.powersetCard 3 := by
      intro E h
      obtain ⟨hE,s⟩ := mem_filter.mp h
      exact mem_powersetCard.mpr ⟨s,c.uniform_shadow E hE⟩
    have eq : H.filter (fun E => E⊆P)=P.powersetCard 3 :=
      eq_of_subset_of_card_le sub (by rw [card_powersetCard,c.uniform_top P hP]; exact inc)
    exact eq ▸ filter_subset ..
  have estimate (on : Prop) [Decidable on] (n : ℕ)
      (un : ∀P∈A,((v∈P)↔on) → ((P.powersetCard 3).filter (fun E => (v∈E)↔on)).card=n) :
      (A.filter (fun P => (v∈P)↔on)).card*n≤
        (H.filter (fun E => (v∈E)↔on)).card+(A.filter (fun P => (v∈P)↔on)).card.choose 2 := by
    let B := A.filter (fun P => (v∈P)↔on)
    let f (P : Finset ℕ) := (P.powersetCard 3).filter (fun E => (v∈E)↔on)
    have one (P) (hp : P∈B) (Q) (hq : Q∈B) (diff : P≠Q) : (f P∩f Q).card≤1 := by
      apply (card_le_card (inter_subset_inter (filter_subset ..) (filter_subset ..))).trans
      exact facet_one (c.uniform_top P (mem_filter.mp hp).1) (c.uniform_top Q (mem_filter.mp hq).1) diff
    have low := union_lower B f n (fun P hP => un P (mem_filter.mp hP).1 (mem_filter.mp hP).2) one
    have sub : B.biUnion f⊆H.filter (fun E => (v∈E)↔on) := by
      intro E he
      obtain ⟨P,hP,hE⟩ := mem_biUnion.mp he
      exact mem_filter.mpr ⟨allFacets P (mem_filter.mp hP).1 (mem_filter.mp hE).1,(mem_filter.mp hE).2⟩
    exact low.trans (Nat.add_le_add_right (card_le_card sub) _)
  have off := estimate False 4 (fun P hP h => by
    have nv : v∉P := by simpa using h
    have all : (P.powersetCard 3).filter (fun E => (v∈E)↔False)=P.powersetCard 3 :=
      filter_eq_self.mpr (fun E he => by simpa using fun hv => nv ((mem_powersetCard.mp he).1 hv))
    rw [all,card_powersetCard,c.uniform_top P hP]; decide)
  have on := estimate True 3 (fun P hP h => by
    have vp : v∈P := by simpa using h
    have absent : (P.powersetCard 3).filter (fun E => v∉E)={P.erase v} := by
      ext E
      constructor
      · intro he
        obtain ⟨inP,nv⟩ := mem_filter.mp he
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp inP
        exact mem_singleton.mpr (eq_of_subset_of_card_le (fun x hx => mem_erase.mpr
          ⟨fun eq => nv (eq ▸ hx),sub hx⟩) (by rw [card_erase_of_mem vp,c.uniform_top P hP,sz]))
      · intro he
        obtain rfl := mem_singleton.mp he
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset ..,by rw [card_erase_of_mem vp,c.uniform_top P hP]⟩,notMem_erase v P⟩
    have tally := card_filter_add_card_filter_not (s:=P.powersetCard 3) (fun E => v∈E)
    rw [absent,card_singleton,card_powersetCard,c.uniform_top P hP] at tally
    change ((P.powersetCard 3).filter (fun E => v∈E)).card+1=4 at tally
    simpa using (show ((P.powersetCard 3).filter (fun E => v∈E)).card=3 by omega))
  simp only [iff_false,iff_true] at off on
  have atot := card_filter_add_card_filter_not (s:=A) (fun E => v∈E)
  have htot := card_filter_add_card_filter_not (s:=H) (fun E => v∈E)
  rw [c.top_size] at atot
  generalize he : (A.filter (fun P => v∈P)).card=e at *
  generalize hf : (A.filter (fun P => v∉P)).card=f at *
  have pair : e=1 ∧ f=5 ∨ e=2 ∧ f=4 ∨ e=3 ∧ f=3 ∨ e=4 ∧ f=2 := by omega
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Nat.choose] at off on <;> omega

/-- Example 4.7 and its six-set description in Section 7.1. The
projected construction deletes the three unions of two of three disjoint
pairs. The ordinary four-set shadow minimum is exactly thirteen. -/
theorem six_set_comparison : partialMinimum 5 6 1≤12 ∧ partialMinimum 4 6 0=13 := by
  let A := (range 6).powersetCard 5
  let H := (range 6).powersetCard 4\({{0,1,2,3},{0,1,4,5},{2,3,4,5}} : Finset (Finset ℕ))
  have c : Certificate 5 6 1 A H := by
    constructor
    · decide
    · intro T h; exact (mem_powersetCard.mp h).2
    · intro E h; exact (mem_powersetCard.mp (mem_sdiff.mp h).1).2
    · unfold PartialShadow; decide
  have cu : H.card=12 := by decide
  refine ⟨Nat.sInf_le (s:=achievable 5 6 1) ⟨A,H,c,cu⟩,Nat.le_antisymm ?_ ?_⟩
  · let B := insert ({0,1,2,5} : Finset ℕ) ((range 5).powersetCard 4)
    let G := B.biUnion (fun P => P.powersetCard 3)
    have cert : Certificate 4 6 0 B G := by
      constructor
      · decide
      · decide
      · intro E h; obtain ⟨P,_,h⟩ := mem_biUnion.mp h; exact (mem_powersetCard.mp h).2
      · unfold PartialShadow; decide
    exact Nat.sInf_le (s:=achievable 4 6 0) ⟨B,G,cert,by decide⟩
  · obtain ⟨B,G,cert,size⟩ := minimum_certified 4 6 0 (by decide)
    exact size ▸ thirteen cert

end
end TightJoints.SetTheory
