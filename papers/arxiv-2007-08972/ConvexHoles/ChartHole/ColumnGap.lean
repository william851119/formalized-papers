import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace ConvexHoles
open Finset
variable {α : Type*} [LinearOrder α]

/-- The inputs to a recursive column selection form an interval of the original columns. -/
structure ColumnInterval (S T : Finset α) : Prop where
  subset : T ⊆ S
  between : ∀ {a b x}, a ∈ T → b ∈ T → x ∈ S → a < x → x < b → x ∈ T

/-- A maximum-rank column on one side of a whole interval. Every column met
on the way from the pivot to that interval has smaller rank. -/
def ColumnPivot (S T : Finset α) (rank : α → ℕ) (p : α) (right : Bool) : Prop :=
  if right then
    ∀ a ∈ T, a < p ∧ ∀ x ∈ S, a ≤ x → x < p → rank x < rank p
  else
    ∀ a ∈ T, p < a ∧ ∀ x ∈ S, p < x → x ≤ a → rank x < rank p

private def before (P : Finset α) (a : α) := P.filter (· < a)

private theorem before_mono (P : Finset α) {a b : α} (h : a ≤ b) :
    before P a ⊆ before P b :=
  fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 h⟩

/-- Removing all columns of maximum rank leaves a large interval. The set of
maximum-rank columns to the left identifies the interval and its bordering pivot. -/
theorem column_gap_exists (S : Finset α) (rank : α → ℕ) (K n : ℕ) (hn : 0 < n)
    (cap : ∀ r, (S.filter (fun x => rank x = r)).card ≤ K)
    (sz : K + 2^K * n ≤ S.card) :
    ∃ T p right, ColumnInterval S T ∧ n ≤ T.card ∧ p ∈ S ∧ ColumnPivot S T rank p right := by
  classical
  have spos : 0 < S.card := lt_of_lt_of_le (Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) hn)) sz
  obtain ⟨p₀,hp₀,htop⟩ := S.exists_max_image rank (card_pos.mp spos)
  let P := S.filter (fun x => rank x = rank p₀)
  let R := S \ P
  have psub : P ⊆ S := filter_subset ..
  have p₀P : p₀ ∈ P := mem_filter.mpr ⟨hp₀,rfl⟩
  have pcap : P.card ≤ K := cap _
  have rcard : R.card = S.card - P.card := card_sdiff_of_subset psub
  have pigeon : P.powerset.card * n ≤ R.card := by
    rw [card_powerset,rcard]
    have powle : 2^P.card ≤ 2^K := Nat.pow_le_pow_right (by decide) pcap
    have := Nat.mul_le_mul_right n powle
    omega
  have maps : ∀ a ∈ R, before P a ∈ P.powerset :=
    fun a _ => mem_powerset.mpr (filter_subset ..)
  obtain ⟨L,_,hL⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps
    (show P.powerset.Nonempty from ⟨∅,mem_powerset.mpr (empty_subset _)⟩) pigeon
  let T := R.filter (fun a => before P a = L)
  have memT {a} : a ∈ T ↔ (a ∈ S ∧ a ∉ P) ∧ before P a = L := by
    simp [T,R]
  have interval : ColumnInterval S T := by
    refine ⟨fun _ ha => (memT.mp ha).1.1,?_⟩
    intro a b x ha hb hx ax xb
    have la := (memT.mp ha).2
    have lb := (memT.mp hb).2
    have middle : before P x = L := by
      apply Subset.antisymm
      · exact lb ▸ before_mono P xb.le
      · exact la ▸ before_mono P ax.le
    apply memT.mpr
    refine ⟨⟨hx,fun xp => ?_⟩,middle⟩
    have xl : x ∈ L := lb ▸ mem_filter.mpr ⟨xp,xb⟩
    have xa : x < a := (mem_filter.mp (show x ∈ before P a from la ▸ xl)).2
    exact ax.asymm xa
  have smaller {x} (hx : x ∈ S) (out : x ∉ P) : rank x < rank p₀ :=
    lt_of_le_of_ne (htop x hx) (fun h => out (mem_filter.mpr ⟨hx,h⟩))
  obtain ⟨a₀,ha₀⟩ := card_pos.mp (lt_of_lt_of_le hn hL)
  have lsub : L ⊆ P := (memT.mp ha₀).2 ▸ filter_subset ..
  by_cases ne : L.Nonempty
  · let p := L.max' ne
    have pl : p ∈ L := max'_mem ..
    have pp := lsub pl
    refine ⟨T,p,false,interval,hL,psub pp,?_⟩
    change ∀ a ∈ T, p < a ∧ ∀ x ∈ S, p < x → x ≤ a → rank x < rank p
    intro a ha
    obtain ⟨⟨_,an⟩,la⟩ := memT.mp ha
    have pa : p < a := (mem_filter.mp (show p ∈ before P a from la ▸ pl)).2
    refine ⟨pa,fun x hx px xa => ?_⟩
    rw [(mem_filter.mp pp).2]
    apply smaller hx
    intro xp
    have xalt := lt_of_le_of_ne xa (fun eq => an (eq ▸ xp))
    have xl : x ∈ L := la ▸ mem_filter.mpr ⟨xp,xalt⟩
    exact px.not_ge (le_max' L x xl)
  · let p := P.min' ⟨p₀,p₀P⟩
    have pp : p ∈ P := min'_mem ..
    refine ⟨T,p,true,interval,hL,psub pp,?_⟩
    change ∀ a ∈ T, a < p ∧ ∀ x ∈ S, a ≤ x → x < p → rank x < rank p
    intro a ha
    obtain ⟨⟨_,an⟩,la⟩ := memT.mp ha
    have ap : a < p := by
      refine lt_of_not_ge fun h => ?_
      have pa := lt_of_le_of_ne h (fun eq => an (eq ▸ pp))
      exact ne ⟨p,la ▸ mem_filter.mpr ⟨pp,pa⟩⟩
    refine ⟨ap,fun x hx _ xp => ?_⟩
    rw [(mem_filter.mp pp).2]
    exact smaller hx (fun xP => xp.not_ge (min'_le P x xP))

end ConvexHoles
