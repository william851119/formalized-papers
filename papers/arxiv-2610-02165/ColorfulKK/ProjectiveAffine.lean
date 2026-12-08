import ColorfulKK.ProjectiveModel
import ColorfulKK.AffineDirections

namespace ColorfulKK.ProjectiveIncidence
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] {q : ℕ} (D : ProjectiveIncidence P q)

def through {x y : P} (ne : x≠y) := (D.join x y ne).choose
theorem through_spec {x y : P} (ne : x≠y) :
    D.through ne∈D.lines ∧ x∈D.through ne ∧ y∈D.through ne := (D.join x y ne).choose_spec.1
theorem through_eq {x y : P} (ne : x≠y) {l : Finset P} (line : l∈D.lines) (hx : x∈l) (hy : y∈l) :
    D.through ne=l := ((D.join x y ne).choose_spec.2 _ ⟨line,hx,hy⟩).symm

variable (inf : Finset P) (hi : inf∈D.lines)
abbrev Aff (inf : Finset P) := ↥(infᶜ)

private theorem outside (x : Aff inf) : x.val∉inf := mem_compl.mp x.prop
private theorem distinct {x : Aff inf} {u : ↥inf} : x.val≠u.val := fun h=>outside inf x (h ▸ u.prop)
private theorem coe_distinct {x y : Aff inf} (ne : x≠y) : x.val≠y.val := fun h=>ne (Subtype.ext h)
private theorem line_ne {x : Aff inf} {l : Finset P} (hx : x.val∈l) : l≠inf := by
  rintro rfl
  exact outside _ x hx

include hi in
private theorem limit_exists {l : Finset P} (hl : l∈D.lines) (ne : l≠inf) : ∃! u : ↥inf,u.val∈l := by
  obtain ⟨z,hz⟩ := card_eq_one.mp (D.meet l hl inf hi ne)
  have both : z∈l ∧ z∈inf := mem_inter.mp (hz ▸ mem_singleton_self z)
  exact ⟨⟨z,both.2⟩,both.1,fun u hu=>Subtype.ext (mem_singleton.mp (hz ▸ mem_inter.mpr ⟨hu,u.prop⟩))⟩

def direction {x y : Aff inf} (ne : x≠y) : ↥inf :=
  (D.limit_exists inf hi (D.through_spec (coe_distinct inf ne)).1 (line_ne inf (D.through_spec (coe_distinct inf ne)).2.1)).choose

theorem direction_mem {x y : Aff inf} (ne : x≠y) : (D.direction inf hi ne).val∈D.through (coe_distinct inf ne) :=
  (D.limit_exists inf hi (D.through_spec _).1 (line_ne inf (D.through_spec (coe_distinct inf ne)).2.1)).choose_spec.1

theorem dir_eq_iff {x y : Aff inf} (ne : x≠y) (u : ↥inf) :
    D.direction inf hi ne=u ↔ y.val∈D.through (distinct inf (x:=x) (u:=u)) := by
  let l := D.through (coe_distinct inf ne)
  have spec := D.through_spec (coe_distinct inf ne)
  have atInfinity : D.direction inf hi ne=u ↔ u.val∈l := by
    constructor
    · rintro rfl
      exact D.direction_mem inf hi ne
    · intro hu
      exact ((D.limit_exists inf hi spec.1 (line_ne inf spec.2.1)).choose_spec.2 u hu).symm
  rw [atInfinity]
  constructor
  · intro hu
    rw [D.through_eq _ spec.1 spec.2.1 hu]
    exact spec.2.2
  · intro hy
    have s := D.through_spec (distinct inf (x:=x) (u:=u))
    change u.val∈D.through (coe_distinct inf ne)
    rw [D.through_eq _ s.1 s.2.1 hy]
    exact s.2.2

def directionIndex := inf.equivFinOfCardEq (D.size inf hi)

def affineGraph : Graph (Aff inf) (q+1) where
  color x y := if ne : x=y then none else some (D.directionIndex inf hi (D.direction inf hi ne))
  loopless _ := dif_pos rfl
  symm x y := by
    by_cases eq : x=y
    · subst y; rfl
    simp only [dif_neg eq,dif_neg (Ne.symm eq),Option.some.injEq,Equiv.apply_eq_iff_eq]
    apply (D.dir_eq_iff inf hi eq _).mpr
    have rev := D.through_spec (coe_distinct inf (Ne.symm eq))
    have atU := D.direction_mem inf hi (Ne.symm eq)
    rw [D.through_eq _ rev.1 rev.2.2 atU]
    exact rev.2.1

theorem affine_line {x y : Aff inf} (u : ↥inf) : y∈(D.affineGraph inf hi).line x (D.directionIndex inf hi u) ↔
    y.val∈D.through (distinct inf (x:=x) (u:=u)) := by
  rw [Graph.mem_line]
  by_cases eq : x=y
  · subst y
    exact iff_of_true (Or.inl rfl) (D.through_spec _).2.1
  · simp only [Ne.symm eq,false_or,affineGraph,dif_neg eq,Option.some.injEq,Equiv.apply_eq_iff_eq,D.dir_eq_iff]

private def affine_line_equiv (x : Aff inf) (u : ↥inf) :
    ↥((D.affineGraph inf hi).line x (D.directionIndex inf hi u)) ≃
    ↥(D.through (distinct inf (x:=x) (u:=u)) \ inf) where
  toFun y := ⟨y.val.val,mem_sdiff.mpr ⟨(D.affine_line inf hi u).mp y.prop,outside inf y.val⟩⟩
  invFun z := ⟨⟨z.val,mem_compl.mpr (mem_sdiff.mp z.prop).2⟩,(D.affine_line inf hi u).mpr (mem_sdiff.mp z.prop).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem affine_lineModel : (D.affineGraph inf hi).LineModel := by
  have size := D.size inf hi
  refine ⟨by have := D.order_ge_two; omega,?_,fun _ _ ne=>by simp [affineGraph,ne],?_,?_⟩
  · simp [Aff,D.points,size]
  · intro x c
    obtain ⟨u,rfl⟩ := (D.directionIndex inf hi).surjective c
    have eq := Fintype.card_congr (D.affine_line_equiv inf hi x u)
    simp only [Fintype.card_coe] at eq
    rw [eq]
    let l := D.through (distinct inf (x:=x) (u:=u))
    have s := D.through_spec (distinct inf (x:=x) (u:=u))
    have a := D.size _ s.1
    have b := D.meet _ s.1 _ hi (line_ne inf s.2.1)
    have c := card_sdiff_add_card_inter l inf
    change (l \ inf).card=q+1-1
    change l.card=q+1 at a
    change (l∩inf).card=1 at b
    omega
  · intro x c y hy
    obtain ⟨u,rfl⟩ := (D.directionIndex inf hi).surjective c
    have onLine := (D.affine_line inf hi u).mp hy
    have s := D.through_spec (distinct inf (x:=x) (u:=u))
    ext z
    rw [D.affine_line inf hi u,D.affine_line inf hi u,D.through_eq _ s.1 onLine s.2.2]

end
end ColorfulKK.ProjectiveIncidence
