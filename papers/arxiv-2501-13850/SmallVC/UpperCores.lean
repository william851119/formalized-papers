import SmallVC.UpperCollisions

namespace SmallVC
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

/-- The two distinct witnesses of a repeated edge are obtained by adding
one of its two outside vertices to their common (d−2)-core. -/
structure CorePair (F : Finset (Finset α)) (w : Finset α → Finset α)
    (J D C : Finset α) (d : ℕ) where
  collision : Collision F w J D d
  sub : C ⊆ D
  size : C.card+2=d
  tag : α → α
  hits : ∀ v∈D\C, tag v∈J ∧ insert (tag v) D∈F ∧ w (insert (tag v) D)=insert v C
  injective : Set.InjOn tag (D\C : Finset α)

theorem Collision.corePair {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D : Finset α} {d : ℕ} (c : Collision F w J D d)
    (ne : w (insert c.left D) ≠ w (insert c.right D)) :
    ∃ C, Nonempty (CorePair F w J D C d) := by
  let L := w (insert c.left D)
  let R := w (insert c.right D)
  have dl : (D\L).card=1 := by rw [card_sdiff_of_subset c.first_sub]; have := c.first_card; have := c.size; omega
  have dr : (D\R).card=1 := by rw [card_sdiff_of_subset c.second_sub]; have := c.second_card; have := c.size; omega
  obtain ⟨u,qu⟩ := card_eq_one.mp dl
  obtain ⟨v,qv⟩ := card_eq_one.mp dr
  have um : u∈D\L := qu ▸ mem_singleton_self u
  have vm : v∈D\R := qv ▸ mem_singleton_self v
  have subL : L⊆D := c.first_sub
  have subR : R⊆D := c.second_sub
  have ml (x : α) : x∈L ↔ x∈D ∧ x≠u := by
    constructor
    · exact fun hx => ⟨subL hx,fun e => (mem_sdiff.mp um).2 (e ▸ hx)⟩
    · intro ⟨xd,xu⟩
      by_contra nx
      exact xu (mem_singleton.mp (qu ▸ mem_sdiff.mpr ⟨xd,nx⟩))
  have mr (x : α) : x∈R ↔ x∈D ∧ x≠v := by
    constructor
    · exact fun hx => ⟨subR hx,fun e => (mem_sdiff.mp vm).2 (e ▸ hx)⟩
    · intro ⟨xd,xv⟩
      by_contra nx
      exact xv (mem_singleton.mp (qv ▸ mem_sdiff.mpr ⟨xd,nx⟩))
  have uv : u≠v := by
    intro h
    apply ne
    change L=R
    ext x
    rw [ml,mr,h]
  let C := L∩R
  have cd : C⊆D := inter_subset_left.trans subL
  have outside : D\C={u,v} := by
    ext x
    simp only [C,mem_sdiff,mem_inter,ml,mr,mem_insert,mem_singleton]
    constructor
    · tauto
    · rintro (rfl|rfl)
      · exact ⟨(mem_sdiff.mp um).1,by simp⟩
      · exact ⟨(mem_sdiff.mp vm).1,by simp⟩
  have gl : L=insert v C := by ext x; simp only [C,mem_insert,mem_inter,ml,mr]; grind
  have gr : R=insert u C := by ext x; simp only [C,mem_insert,mem_inter,ml,mr]; grind
  have coreSize : C.card+2=d := by
    have eq := card_sdiff_of_subset cd
    rw [outside,card_pair uv] at eq
    have := c.size
    omega
  let tag (x : α) := if x=v then c.left else c.right
  refine ⟨C,⟨⟨c,cd,coreSize,tag,?_,?_⟩⟩⟩
  · intro x hx
    rcases (show x=u ∨ x=v by simpa [outside] using hx) with rfl|rfl
    · simpa [tag,uv] using And.intro c.right_mem (And.intro c.second gr)
    · simpa [tag] using And.intro c.left_mem (And.intro c.first gl)
  · intro x hx y hy h
    have mx : x=u ∨ x=v := by simpa [outside] using hx
    have my : y=u ∨ y=v := by simpa [outside] using hy
    rcases mx with rfl|rfl <;> rcases my with rfl|rfl <;> simp_all [tag,c.ne,c.ne.symm]

theorem CorePair.petals_card {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D C : Finset α} {d : ℕ} (h : CorePair F w J D C d) : (D\C).card=2 := by
  rw [card_sdiff_of_subset h.sub,h.collision.size]
  have := h.size
  omega

theorem CorePair.petals_disjoint {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D E C : Finset α} {d : ℕ} (h : CorePair F w J D C d) (k : CorePair F w J E C d)
    (wit : ∀ A∈F, Missing F A (w A)) (ne : D≠E) : Disjoint (D\C) (E\C) := by
  apply disjoint_left.mpr
  intro x xd xe
  obtain ⟨xJ,member,eq⟩ := h.hits x xd
  have miss := eq ▸ wit _ member
  have xs := mem_sdiff.mp xd
  have sz : (insert x C).card+1=d := by rw [card_insert_of_notMem xs.2]; have := h.size; omega
  exact k.collision.excludes miss (insert_subset xs.1 h.sub) sz h.collision.size h.collision.dis
    xJ ne (insert_subset (mem_sdiff.mp xe).1 k.sub)

theorem CorePair.cross_missing {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D E C : Finset α} {d : ℕ} (h : CorePair F w J D C d) (k : CorePair F w J E C d)
    (wit : ∀ A∈F, Missing F A (w A)) (ne : D≠E) :
    ∃ p∈D\C, ∃ q∈E\C, insert p (insert q C)∉outsideEdges F J := by
  have dis := h.petals_disjoint k wit ne
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<(D\C).card by rw [h.petals_card]; decide)
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1<(E\C).card by rw [k.petals_card]; decide)
  have choice : ∃ q∈E\C, h.tag p ≠ k.tag q := by
    by_cases eq : h.tag p=k.tag u
    · exact ⟨v,hv,fun e => uv (k.injective hu hv (eq.symm.trans e))⟩
    · exact ⟨u,hu,eq⟩
  obtain ⟨q,hq,diff⟩ := choice
  have pE : p∉E := fun pe => disjoint_left.mp dis hp (mem_sdiff.mpr ⟨pe,(mem_sdiff.mp hp).2⟩)
  have qD : q∉D := fun qd => disjoint_left.mp dis (mem_sdiff.mpr ⟨qd,(mem_sdiff.mp hq).2⟩) hq
  have pq : p≠q := fun e => pE (e ▸ (mem_sdiff.mp hq).1)
  let Q := insert p (insert q C)
  have pC : p∉C := (mem_sdiff.mp hp).2
  have qC : q∉C := (mem_sdiff.mp hq).2
  have sizeQ : Q.card=d := by
    rw [show Q=insert p (insert q C) from rfl,card_insert_of_notMem (by simpa [pq] using pC),card_insert_of_notMem qC]
    have := h.size
    omega
  have qj : Disjoint Q J := by
    apply disjoint_left.mpr
    intro x m xj
    rcases mem_insert.mp m with rfl|m
    · exact disjoint_left.mp h.collision.dis (mem_sdiff.mp hp).1 xj
    rcases mem_insert.mp m with rfl|m
    · exact disjoint_left.mp k.collision.dis (mem_sdiff.mp hq).1 xj
    · exact disjoint_left.mp h.collision.dis (h.sub m) xj
  refine ⟨p,hp,q,hq,?_⟩
  intro yes
  obtain ⟨j,jJ,member⟩ := outside_edge_color yes
  have force {A : Finset α} (t : CorePair F w J A C d) {x : α} (hx : x∈A\C)
      (xq : insert x C⊆Q) (no : A≠Q) : j=t.tag x := by
    obtain ⟨xJ,mem,eq⟩ := t.hits x hx
    apply tag_forced (eq ▸ wit _ mem) (insert_subset (mem_sdiff.mp hx).1 t.sub) _ t.collision.size
      sizeQ no t.collision.dis qj xJ jJ member xq
    rw [card_insert_of_notMem (mem_sdiff.mp hx).2]
    have := t.size
    omega
  have a := force h hp (by dsimp [Q]; intro z hz; simpa only [mem_insert] using (mem_insert.mp hz).imp_right (fun zc => Or.inr zc))
    (fun eq => qD (eq ▸ (show q∈Q by simp [Q])))
  have b := force k hq (subset_insert ..) (fun eq => pE (eq ▸ (show p∈Q by simp [Q])))
  exact diff (a.symm.trans b)

end
end SmallVC
