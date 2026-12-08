import ConvexHoles.QuarterGeometry
import ConvexHoles.QuarterCounts
import ConvexHoles.QuarterSandwich

namespace ConvexHoles
open Finset FiveDimensionalNet
open scoped Classical
noncomputable section

/-- A full 32-point bin contains eight points in its first quarter. At most
one of these eight has the prescribed four tail prefixes. -/
private theorem first_quarter {m n : ℕ} {Y : Finset (BinaryPoint 5 m)}
    (net : BinaryAlmostNet Y n 2 0) (p : Prefix) (a : Fin 4 → Prefix)
    (level : p.len+depth a=n) (full : (box Y p (parents a)).card=32) :
    ∃ Q, Q ⊆ box Y p (parents a) ∧ 2≤Q.card ∧ ((box Y p a)∩Q).card≤1 ∧
      ∀ x∈Q, ∀ y∈box Y p (parents a), y∉Q → (x 0).val < (y 0).val := by
  have gap := parent_depth_le a
  have tight : depth a=depth (parents a)+4 := by
    by_contra different
    have cap := box_cap net p (parents a) (e:=3) (by omega)
    omega
  let Q := box Y (quarter p) (parents a)
  have sub : Q ⊆ box Y p (parents a) := by
    intro x hx
    obtain ⟨hy,first,tail⟩ := mem_box.mp hx
    exact mem_box.mpr ⟨hy,quarter_parent first,tail⟩
  have count : Q.card=8 := box_count net _ _ (e:=2) (by
    change n=p.len+2+depth (parents a)+2
    omega)
  have overlap : (box Y p a)∩Q ⊆ box Y (quarter p) a := by
    intro y hy
    obtain ⟨g,q⟩ := mem_inter.mp hy
    exact mem_box.mpr ⟨(mem_box.mp g).1,(mem_box.mp q).2.1,(mem_box.mp g).2.2⟩
  have sparse := quarter_cell_le_one net p a level (tail_positive tight) false false
  refine ⟨Q,sub,by omega,(card_le_card overlap).trans sparse,?_⟩
  intro x hx y hy outside
  by_contra! order
  obtain ⟨mem,first,tails⟩ := mem_box.mp hy
  exact outside (mem_box.mpr ⟨mem,quarter_initial (mem_box.mp hx).2.1 first order,tails⟩)

/-- The five-dimensional exact net with two points per elementary cell is
61-good. This refinement of Proposition 12 suffices for the printed bound. -/
theorem five_exact_good {m n : ℕ} {Y : Finset (BinaryPoint 5 m)}
    (net : BinaryAlmostNet Y n 2 0) : IsGood Y 61 := by
  refine ⟨net.injective,?_⟩
  intro a Z subset cardZ parentMatches
  have root : Z ⊆ box Y Prefix.empty (parents a) := by
    intro x hx
    exact mem_box.mpr ⟨subset hx,Prefix.empty_matches _,parentMatches x hx⟩
  have gap := parent_depth_le a
  have room : depth a<n := by
    by_contra! short
    have cap := box_cap net Prefix.empty (parents a) (e:=4) (by
      change n-(0+depth (parents a))≤4
      omega)
    have small := (card_le_card root).trans cap
    omega
  let r := n-depth a
  have rm : r≤m := (Nat.sub_le ..).trans (net_level_le_word net)
  let key (x : BinaryPoint 5 m) := (x 0).val
  let group (x : BinaryPoint 5 m) := key x / 2^(m-r)
  have valid (x) : group x<2^r := (Prefix.ofWord r rm (x 0)).addr.isLt
  let bin (tail : Fin 4 → Prefix) (j : ℕ) := if h : j<2^r then
    box Y (⟨r,⟨j,h⟩⟩ : Prefix) tail else ∅
  have mem_bin (tail : Fin 4 → Prefix) (j) (x) :
      x∈bin tail j ↔ x∈Y ∧ group x=j ∧ ∀ i, (tail i).Matches (x i.succ) := by
    by_cases h : j<2^r
    · simp only [bin,dif_pos h,mem_box,Prefix.Matches,rm,true_and]
      rfl
    · have ne : group x ≠ j := fun e => h (e ▸ valid x)
      simp [bin,h,ne]
  have cover z (hz : z∈Z) : z∈bin (parents a) (group z) :=
    (mem_bin ..).mpr ⟨subset hz,rfl,parentMatches z hz⟩
  have inner j : bin a j ⊆ bin (parents a) j := by
    intro y hy
    obtain ⟨mem,num,tails⟩ := (mem_bin ..).mp hy
    exact (mem_bin ..).mpr ⟨mem,num,fun i => Prefix.matches_parent (tails i)⟩
  have address j y (hy : y∈bin a j) : group y=j := ((mem_bin ..).mp hy).2.1
  have level : r+depth a=n := by dsimp [r]; omega
  have counts z (_ : z∈Z) : (bin (parents a) (group z)).card≤32 ∧ 2≤(bin a (group z)).card := by
    let p : Prefix := ⟨r,⟨group z,valid z⟩⟩
    have cap := box_cap net p (parents a) (e:=4) (by change n-(r+depth (parents a))≤4; omega)
    have exactCount := box_count net p a (e:=0) (by simpa [p] using level.symm)
    simp only [bin,dif_pos (valid z)]
    exact ⟨cap,exactCount.ge⟩
  have injective : Set.InjOn key (Z : Set _) := by
    intro x hx y hy eq
    exact net.injective 0 (subset hx) (subset hy) (Fin.ext eq)
  obtain ⟨j,y,hy,x,hx,z,hz,left,right⟩ := sandwich_bins_quarter Z key group
    (bin (parents a)) (bin a) (by omega) (fun h => Nat.div_le_div_right h)
    injective cover inner address counts (by
      intro z _ full
      simp only [bin,dif_pos (valid z)] at full ⊢
      obtain ⟨Q,subQ,sizeQ,small,ordered⟩ := first_quarter net _ a level full
      refine ⟨Q,subQ,sizeQ,?_,ordered⟩
      convert small using 2
      ext x
      simp only [mem_inter])
  obtain ⟨mem,_,tail⟩ := (mem_bin ..).mp hy
  exact ⟨y,mem,tail,x,hx,z,hz,left,right⟩

end
end ConvexHoles
