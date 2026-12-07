import RedBlue.SectorsAtRed

namespace RedBlue
open ConvexHoles Finset Real Set
open scoped Classical
noncomputable section

/-- Strict cyclic order on three coordinates within a single turn. -/
def circularBetween (a s b : ℝ) : Prop :=
  (a<s ∧ s<b) ∨ (s<b ∧ b<a) ∨ (b<a ∧ a<s)

theorem circularBetween_cut (t : ℝ) (c a x b : Point) :
    circularBetween (cutAngle t c a) (cutAngle t c x) (cutAngle t c b) ↔
      circularBetween (rawAngle c a) (rawAngle c x) (rawAngle c b) := by
  have diff (p q : Point) : rawAngle c p < rawAngle c q+2*π :=
    Complex.arg_lt_arg_add_two_pi _ _
  have h₁ := diff a x
  have h₂ := diff x a
  have h₃ := diff b x
  have h₄ := diff x b
  have h₅ := diff a b
  have h₆ := diff b a
  unfold cutAngle circularBetween
  split_ifs <;> grind

def prevIndex (n i : ℕ) := if i=0 then n-1 else i-1

private theorem prev_lt {i n : ℕ} (h : i<n) : prevIndex n i < n := by
  unfold prevIndex
  split_ifs <;> omega

private theorem prev_inj {i j n : ℕ} (hi : i<n) (hj : j<n)
    (h : prevIndex n i = prevIndex n j) : i=j := by
  unfold prevIndex at h
  split_ifs at h <;> omega

/-- Every oriented arc with no intervening ray is a consecutive pair of
indices, including the pair which crosses the cut of the sorted list. -/
theorem RadialPath.predecessor_of_gap {S : Finset Point} {c : Point}
    (P : RadialPath S c) {a b : Point} (ha : a∈S.erase c) (hb : b∈S.erase c)
    (ab : a≠b) (empty : ∀ x∈S.erase c,
      ¬circularBetween (rawAngle c a) (rawAngle c x) (rawAngle c b)) :
    ∃ j∈range (S.erase c).card, P.point j=b ∧ P.point (prevIndex (S.erase c).card j)=a := by
  let i := P.ray.symm ⟨a,ha⟩
  let j := P.ray.symm ⟨b,hb⟩
  have A : (P.ray i : Point)=a := congrArg Subtype.val (P.ray.apply_symm_apply _)
  have B : (P.ray j : Point)=b := congrArg Subtype.val (P.ray.apply_symm_apply _)
  let key (k : Fin (S.erase c).card) := cutAngle P.cut c (P.ray k)
  have m : StrictMono key := P.increasing
  have none (k) : ¬ circularBetween (key i) (key k) (key j) := by
    dsimp only [key]
    rw [A,B,circularBetween_cut]
    exact empty _ (P.ray k).2
  have neq : i≠j := fun eq => ab (A.symm.trans ((congrArg (fun k => (P.ray k : Point)) eq).trans B))
  have ci := i.isLt
  have cj := j.isLt
  have index : prevIndex (S.erase c).card j.val=i.val := by
    rcases lt_or_gt_of_ne neq with lo|hi
    · have eq : i.val+1=j.val := by
        by_contra no
        have ord : i.val<j.val := lo
        let k : Fin (S.erase c).card := ⟨i.val+1,by omega⟩
        have ik : i<k := Nat.lt_succ_self _
        have kj : k<j := show i.val+1<j.val by omega
        exact none k (Or.inl ⟨m ik,m kj⟩)
      unfold prevIndex
      split_ifs <;> omega
    · have zero : j.val=0 := by
        by_contra nonzero
        let k : Fin (S.erase c).card := ⟨0,by omega⟩
        have kj : k<j := show 0<j.val by omega
        exact none k (Or.inr (Or.inl ⟨m kj,m hi⟩))
      have last : i.val+1=(S.erase c).card := by
        by_contra no
        let k : Fin (S.erase c).card := ⟨i.val+1,by omega⟩
        have ik : i<k := Nat.lt_succ_self _
        exact none k (Or.inr (Or.inr ⟨m hi,m ik⟩))
      simp [prevIndex,zero]; omega
  refine ⟨j.val,mem_range.mpr cj,by simpa [point,cj] using B,?_⟩
  rw [index]
  simpa [point,ci] using A

/-- In a cyclic two-color word there are equally many transitions of
each orientation. This includes words in which a color is absent. -/
theorem RadialPath.occupied_swap {R B : Finset Point} {c : Point}
    (P : RadialPath (R∪B) c) (dis : Disjoint R B) :
    (P.occupied R B).card=(P.occupied B R).card := by
  let n := ((R∪B).erase c).card
  let f := P.point
  let cur := (range n).filter (fun i => f i∈R)
  let prev := (range n).filter (fun i => f (prevIndex n i)∈R)
  have eq : prev.image (prevIndex n)=cur := by
    ext j
    constructor
    · rintro h
      obtain ⟨i,ia,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (prev_lt (mem_range.mp (mem_filter.mp ia).1)),(mem_filter.mp ia).2⟩
    · intro h
      obtain ⟨jR,hr⟩ := mem_filter.mp h
      have hj := mem_range.mp jR
      let i := if j+1=n then 0 else j+1
      have hi : i<n := by dsimp [i]; split_ifs <;> omega
      have jj : prevIndex n i=j := by
        by_cases h : j+1=n
        · simp [prevIndex,i,h]
          omega
        · simp [prevIndex,i,h]
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,jj ▸ hr⟩,jj⟩
  have count : prev.card=cur.card := by
    rw [←eq]
    exact (card_image_of_injOn (fun x hx y hy e =>
      prev_inj (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1) e)).symm
  have color {i} (h : i<n) : f i∉R ↔ f i∈B := by
    have both := (mem_erase.mp (P.point_in h)).2
    exact ⟨fun a => (mem_union.mp both).resolve_left a, fun b a => Finset.disjoint_left.mp dis a b⟩
  have ent : P.occupied R B = prev \ cur := by
    ext i
    simp only [RadialPath.occupied,prev,cur,Finset.mem_sdiff,mem_filter,Finset.mem_range]
    change (i<n ∧ f i∈B ∧ f (prevIndex n i)∈R) ↔ (i<n ∧ f (prevIndex n i)∈R) ∧ ¬(i<n ∧ f i∈R)
    by_cases hi : i<n <;> simp [hi]
    rw [color hi]
    tauto
  have ex : P.occupied B R = cur \ prev := by
    ext i
    simp only [RadialPath.occupied,prev,cur,Finset.mem_sdiff,mem_filter,Finset.mem_range]
    change (i<n ∧ f i∈R ∧ f (prevIndex n i)∈B) ↔ (i<n ∧ f i∈R) ∧ ¬(i<n ∧ f (prevIndex n i)∈R)
    by_cases hi : i<n <;> simp [hi]
    simp [color (prev_lt hi)]
  rw [ent,ex,card_sdiff,card_sdiff,Finset.inter_comm,count]

end
end RedBlue
