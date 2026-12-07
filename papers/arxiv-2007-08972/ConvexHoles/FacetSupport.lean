import ConvexHoles.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.Field.Basic

namespace ConvexHoles
open Finset Module Set
open scoped Classical
noncomputable section
variable {d : ℕ}
private abbrev DualSpace (d : ℕ) := Module.Dual ℝ (Space d)

private theorem span_rank_le {S : Finset (Space d)} (ex : S.Nonempty) :
    finrank ℝ (affineSpan ℝ (S : Set (Space d))).direction + 1≤S.card := by
  haveI : Nonempty ↥S := ex.to_subtype
  have h := finrank_vectorSpan_range_add_one_le ℝ (fun x : ↥S => (x : Space d))
  have range : Set.range (fun x : ↥S => (x : Space d))=(S : Set _) := Subtype.range_coe
  rw [range] at h
  rw [direction_affineSpan]
  simpa only [Fintype.card_coe] using h

private theorem constant_on_span {S : Finset (Space d)} (f : DualSpace d)
    (kill : (affineSpan ℝ (S : Set (Space d))).direction.map f=⊥) {u v : Space d}
    (hu : u∈S) (hv : v∈S) : f u=f v := by
  let L := affineSpan ℝ (S : Set (Space d))
  have mem : u-v∈L.direction := L.vsub_mem_direction (subset_affineSpan _ _ hu) (subset_affineSpan _ _ hv)
  have zero : f (u-v)∈L.direction.map f := Submodule.mem_map_of_mem mem
  rw [show L.direction.map f=⊥ from kill,Submodule.mem_bot,map_sub,sub_eq_zero] at zero
  exact zero

theorem plane_card_le {V Z : Finset (Space d)} (gp : GeneralPosition V) (sub : Z⊆V)
    (f : DualSpace d) (nz : f≠0) (t : ℝ) : (Z.filter (fun x => f x=t)).card≤d := by
  by_cases empty : (Z.filter (fun x => f x=t)).Nonempty
  · obtain ⟨y,hy⟩ := empty
    let H := AffineSubspace.mk' y (LinearMap.ker f)
    have rank : finrank ℝ H.direction<d := by
      rw [AffineSubspace.direction_mk']
      simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (fun eq => nz (LinearMap.ker_eq_top.mp eq)))
    have inc : Z.filter (fun x => f x=t) ⊆V.filter (·∈H) := by
      intro x hx
      obtain ⟨mem,eq⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨sub mem,?_⟩
      change f (x-y)=0
      rw [map_sub,eq,(mem_filter.mp hy).2,sub_self]
    exact (Finset.card_le_card inc).trans ((gp H rank).trans rank)
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

/-- Every subset of at most d+1 points of a general-position set is
affinely independent, including the empty subset. -/
theorem affineIndependent_of_generalPosition {V S : Finset (Space d)} (gp : GeneralPosition V)
    (sub : S⊆V) (size : S.card≤d+1) : AffineIndependent ℝ (fun x : ↥S => (x : Space d)) := by
  by_cases ex : S.Nonempty
  · let L := affineSpan ℝ (S : Set (Space d))
    have pos := card_pos.mpr ex
    have card : Fintype.card ↥S = (S.card-1)+1 := by rw [Fintype.card_coe]; omega
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ card,show Set.range (fun x : ↥S => (x : Space d))=(S : Set _) from Subtype.range_coe,
      ←direction_affineSpan]
    by_contra! bad
    change finrank ℝ L.direction < S.card-1 at bad
    have h := gp L (by omega)
    have inc : S⊆V.filter (·∈L) := fun x hx => mem_filter.mpr ⟨sub hx,subset_affineSpan _ _ hx⟩
    have bound := (Finset.card_le_card inc).trans h
    omega
  · haveI : IsEmpty ↥S := ⟨fun x => ex ⟨x.val,x.property⟩⟩
    exact affineIndependent_of_subsingleton ℝ _

/-- For at most d points in general position and any further point, find
a linear height taking the same value on the selected points and a
strictly larger value on the specified extra point. -/
theorem separate_selected {V S : Finset (Space d)} (gp : GeneralPosition V) (sub : S⊆V)
    (size : S.card≤d) {b a : Space d} (hb : b∈S) (ha : a∈V) (new : a∉S) :
    ∃g : DualSpace d, (∀s∈S,g s=g b) ∧ g b<g a := by
  let L := affineSpan ℝ (S : Set (Space d))
  have bound := span_rank_le (show S.Nonempty from ⟨b,hb⟩)
  change finrank ℝ L.direction+1≤S.card at bound
  have outside : a∉L := by
    intro inL
    have subset : insert a S ⊆ V.filter (·∈L) := by
      intro z hz
      obtain rfl|old := mem_insert.mp hz
      · exact mem_filter.mpr ⟨ha,inL⟩
      · exact mem_filter.mpr ⟨sub old,subset_affineSpan _ _ old⟩
    have cap := (Finset.card_le_card subset).trans (gp L (by omega))
    rw [card_insert_of_notMem new] at cap
    omega
  have vout : a-b∉L.direction := by
    intro h
    apply outside
    have bL : b∈L := subset_affineSpan ℝ (S : Set (Space d)) hb
    simpa only [vadd_eq_add,sub_add_cancel] using L.vadd_mem_of_mem_direction h bL
  obtain ⟨g,val,kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem vout inferInstance
  have diff : g a≠g b := by rwa [map_sub,sub_ne_zero] at val
  have eq (s) (hs : s∈S) : g s=g b := constant_on_span _ kill hs hb
  rcases lt_or_gt_of_ne diff with low|high
  · exact ⟨-g,fun s hs => by simp [eq s hs],by simpa using low⟩
  · exact ⟨g,eq,high⟩

/-- Move an existing supporting hyperplane until it first touches a new
point. One old off-plane point remains strictly below as a safeguard
against a zero normal. -/
private theorem enlarge_face {V Z : Finset (Space d)} (gp : GeneralPosition V) (sub : Z⊆V)
    (room : d<Z.card) {f : DualSpace d} {t : ℝ} (upper : ∀z∈Z,f z≤t)
    (small : (Z.filter (fun x => f x=t)).card<d)
    (nonempty : (Z.filter (fun x => f x=t)).Nonempty) :
    ∃(g : DualSpace d) (s : ℝ),g≠0 ∧ (∀z∈Z,g z≤s) ∧
      (Z.filter (fun x => f x=t)).card<(Z.filter (fun x => g x=s)).card := by
  let F := Z.filter (fun x => f x=t)
  have fz : F⊆Z := filter_subset ..
  change F.card<d at small
  have two : 1<(Z\F).card := by rw [card_sdiff_of_subset fz]; omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp two
  obtain ⟨az,af⟩ := mem_sdiff.mp ha
  obtain ⟨bz,bf⟩ := mem_sdiff.mp hb
  have fit : (insert b F).card≤d := by rw [card_insert_of_notMem bf]; exact small
  obtain ⟨g,flat,ga⟩ := separate_selected gp (S:=insert b F)
    (Finset.insert_subset (sub bz) (fz.trans sub)) fit (mem_insert_self ..) (sub az) (by simp [ab,af])
  let pos := Z.filter (fun x => g b<g x)
  let R (x : Space d) := (t-f x)/(g x-g b)
  obtain ⟨x,xp,minimal⟩ := exists_min_image pos R ⟨a,mem_filter.mpr ⟨az,ga⟩⟩
  have low {y} (mem : y∈Z) (outside : y∉F) : f y<t :=
    lt_of_le_of_ne (upper y mem) (fun eq => outside (mem_filter.mpr ⟨mem,eq⟩))
  have xout : x∉F := fun h => (mem_filter.mp xp).2.ne (flat x (mem_insert_of_mem h)).symm
  have alpha : 0<R x := div_pos (sub_pos.mpr (low (mem_filter.mp xp).1 xout)) (sub_pos.mpr (mem_filter.mp xp).2)
  let H := f+R x • g
  let s := t+R x*g b
  have touch (y) (hy : y∈F) : H y=s := by
    change f y+R x*g y=t+R x*g b
    rw [(mem_filter.mp hy).2,flat _ (mem_insert_of_mem hy)]
  have newTouch : H x=s := by
    change f x+R x*g x=t+R x*g b
    have e := div_mul_cancel₀ (t-f x) (sub_ne_zero.mpr (mem_filter.mp xp).2.ne')
    change R x*(g x-g b)=t-f x at e
    linarith only [e]
  obtain ⟨y,hy⟩ := nonempty
  have bn : H b<s := by
    change f b+R x*g b<t+R x*g b
    linarith only [low bz bf]
  have hn : H≠0 := by
    intro e
    have yy := touch y hy
    rw [e,LinearMap.zero_apply] at yy bn
    linarith
  refine ⟨H,s,hn,?_,?_⟩
  · intro z hz
    change f z+R x*g z≤t+R x*g b
    by_cases gz : g b<g z
    · have e := (le_div_iff₀ (sub_pos.mpr gz)).mp (minimal z (mem_filter.mpr ⟨hz,gz⟩))
      linarith only [e]
    · exact add_le_add (upper z hz) (mul_le_mul_of_nonneg_left (le_of_not_gt gz) alpha.le)
  · have inc : insert x F⊆Z.filter (fun z => H z=s) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|old
      · exact mem_filter.mpr ⟨(mem_filter.mp xp).1,newTouch⟩
      · exact mem_filter.mpr ⟨fz old,touch _ old⟩
    have larger := Finset.card_le_card inc
    rwa [card_insert_of_notMem xout] at larger

private theorem constant_dual {S : Finset (Space d)} (small : S.card≤d) {b : Space d} (mem : b∈S) :
    ∃f : DualSpace d,f≠0 ∧ ∀x∈S,f x=f b := by
  let U := (affineSpan ℝ (S:Set (Space d))).direction
  have size := span_rank_le (show S.Nonempty from ⟨b,mem⟩)
  have proper : U≠⊤ := by
    intro eq
    change finrank ℝ U+1≤S.card at size
    rw [eq,finrank_top,finrank_euclideanSpace_fin] at size
    omega
  obtain ⟨f,nz,zero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr proper) inferInstance
  exact ⟨f,nz,fun x hx => constant_on_span f zero hx mem⟩

/-- A general-position finite set with at least d points has a supporting
hyperplane containing exactly d of them. The equality case includes a
set of precisely d points in its own affine hyperplane. -/
theorem supporting_facet {V Z : Finset (Space d)} (positive : 0<d) (gp : GeneralPosition V)
    (sub : Z⊆V) (enough : d≤Z.card) :
    ∃(f : Space d →ₗ[ℝ] ℝ) (t : ℝ),f≠0 ∧ (Z.filter (fun z => f z=t)).card=d ∧
      ∀z∈Z,f z≤t := by
  obtain ⟨b,bz⟩ := Finset.card_pos.mp (positive.trans_le enough)
  rcases eq_or_lt_of_le enough with dim|room
  · obtain ⟨f,nz,flat⟩ := constant_dual (S:=Z) dim.ge bz
    refine ⟨f,f b,nz,?_,fun x hx => (flat x hx).le⟩
    rw [filter_eq_self.mpr flat,←dim]
  · let Good (F : Finset (Space d)) : Prop := ∃(f : DualSpace d) (t : ℝ),
      f≠0 ∧ (∀z∈Z,f z≤t) ∧ F=Z.filter (fun z => f z=t) ∧ F.Nonempty
    let C := Z.powerset.filter Good
    have inc {F : Finset (Space d)} (good : Good F) : F∈C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,good⟩
      obtain ⟨f,t,_,_,eq,_⟩ := good
      exact eq ▸ filter_subset ..
    have ex : C.Nonempty := by
      obtain ⟨f,nz,_⟩ := constant_dual (S:={b}) (by simp only [Finset.card_singleton]; omega) (mem_singleton_self b)
      obtain ⟨x,hx,maximal⟩ := exists_max_image Z f ⟨b,bz⟩
      exact ⟨_,inc ⟨f,f x,nz,maximal,rfl,⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩⟩⟩
    obtain ⟨F,hF,largest⟩ := exists_max_image C Finset.card ex
    obtain ⟨f,t,nz,valid,eq,nonempty⟩ := (mem_filter.mp hF).2
    subst F
    refine ⟨f,t,nz,le_antisymm (plane_card_le gp sub f nz t) ?_,valid⟩
    by_contra! small
    obtain ⟨g,s,gnz,all,larger⟩ := enlarge_face gp sub room valid small nonempty
    have pos : 0<(Z.filter (fun z => g z=s)).card := (Nat.zero_le _).trans_lt larger
    exact larger.not_ge (largest _ (inc ⟨g,s,gnz,all,rfl,card_pos.mp pos⟩))

end
end ConvexHoles
