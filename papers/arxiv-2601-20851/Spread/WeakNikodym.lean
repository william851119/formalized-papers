import Spread.Sections

namespace Spread
open Finset
open scoped Classical
noncomputable section
variable {F E K : Type*} [Field F] [Fintype F] [Field E] [Field K] {d : ℕ}

omit [Fintype F] in
theorem Line.atParam_injective (l : Line F d) : Function.Injective l.atParam := by
  have nz : ∃ j,l.direction j≠0 := by
    by_contra! z
    exact l.nonzero (funext z)
  obtain ⟨j,hj⟩:=nz
  intro a b eq
  exact mul_right_cancel₀ hj (add_left_cancel (congrFun eq j))

def linePoints (l : Line F d) := univ.map ⟨l.atParam,l.atParam_injective⟩

theorem mem_linePoints (l : Line F d) (x : Fin d → F) :
    x ∈ linePoints l ↔ ∃ t,l.atParam t=x := by simp [linePoints]

theorem linePoints_card (l : Line F d) : (linePoints l).card=Fintype.card F := by simp [linePoints]

def WitnessFor (N : Finset (Fin d → F)) (x : Fin d → F) (l : Line F d) : Prop :=
  x∈linePoints l ∧ (linePoints l).erase x ⊆ N

def IsNikodym (N : Finset (Fin d → F)) := ∀ x,∃ l,WitnessFor N x l

def IsWeakNikodym (N : Finset (Fin d → F)) := ∀ x∉N,∃ l,WitnessFor N x l

def Associated (N : Finset (Fin d → F)) (L : ↥Nᶜ → Line F d) := ∀ i,WitnessFor N i.val (L i)

theorem IsNikodym.weak {N : Finset (Fin d → F)} (h : IsNikodym N) : IsWeakNikodym N :=
  fun x _ ↦ h x

theorem weak_iff_associated (N : Finset (Fin d → F)) :
    IsWeakNikodym N ↔ ∃ L : ↥Nᶜ → Line F d, Associated N L := by
  constructor
  · intro h
    exact ⟨fun i ↦ (h i.val (mem_compl.mp i.property)).choose,fun i ↦ (h i.val (mem_compl.mp i.property)).choose_spec⟩
  · rintro ⟨L,h⟩ x hx
    exact ⟨L ⟨x,mem_compl.mpr hx⟩,h ⟨x,mem_compl.mpr hx⟩⟩

/-- Distinct missing points have distinct geometric witness lines. -/
theorem associated_injective {N : Finset (Fin d → F)} {L : ↥Nᶜ → Line F d} (h : Associated N L) :
    Function.Injective (fun i ↦ linePoints (L i)) := by
  intro i j eq
  by_contra ne
  have dif : i.val≠j.val := fun e ↦ ne (Subtype.ext e)
  change linePoints (L i)=linePoints (L j) at eq
  have mem : i.val ∈ linePoints (L j) := eq ▸ (h i).1
  exact (mem_compl.mp i.property) ((h j).2 (mem_erase.mpr ⟨dif,mem⟩))

/-- The number of distinct geometric lines is exactly the number of missing points. -/
theorem associated_line_card {N : Finset (Fin d → F)} {L : ↥Nᶜ → Line F d} (h : Associated N L) :
    (univ.image (fun i ↦ linePoints (L i))).card=Nᶜ.card := by
  rw [card_image_of_injective _ (associated_injective h),card_univ,Fintype.card_coe]

theorem associated_intersection {N : Finset (Fin d → F)} {L : ↥Nᶜ → Line F d}
    (h : Associated N L) (i : ↥Nᶜ) : N ∩ linePoints (L i) = (linePoints (L i)).erase i.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨hn,hl⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun eq ↦ mem_compl.mp i.property (eq ▸ hn),hl⟩
  · intro hx
    exact mem_inter.mpr ⟨(h i).2 hx,mem_of_mem_erase hx⟩

def pointEmbedding (φ : F →+* E) (d : ℕ) : (Fin d → F) ↪ (Fin d → E) :=
  ⟨fun x ↦ φ ∘ x,fun _ _ eq ↦ funext (fun j ↦ φ.injective (congrFun eq j))⟩

/-- A point over the original field belongs to the extended line if and only if
it already lies on the original line. A nonzero direction coordinate recovers the parameter. -/
theorem on_extended_line_iff (φ : F →+* E) (l : Line F d) (x : Fin d → F) :
    (∃ t, (l.extend φ).atParam t=pointEmbedding φ d x) ↔ x∈linePoints l := by
  obtain ⟨j,hj⟩ : ∃ j,l.direction j≠0 := by
    by_contra! z
    exact l.nonzero (funext z)
  rw [mem_linePoints]
  constructor
  · rintro ⟨t,ht⟩
    let u := (x j-l.origin j)/l.direction j
    have he : φ (l.origin j)+t*φ (l.direction j)=φ (x j) := congrFun ht j
    have eu : φ u=t := by
      change φ ((x j-l.origin j)/l.direction j)=t
      rw [map_div₀,map_sub,div_eq_iff ((map_ne_zero φ).mpr hj)]
      linear_combination -he
    refine ⟨u,funext (fun k ↦ φ.injective ?_)⟩
    change φ (l.origin k+u*l.direction k)=φ (x k)
    rw [map_add,map_mul,eu]
    exact congrFun ht k
  · rintro ⟨t,rfl⟩
    exact ⟨φ t,funext (fun j ↦ by simp [Line.atParam,Line.extend,pointEmbedding])⟩

def puncturedLift (φ : F →+* E) (N : Finset (Fin d → F)) (L : ↥Nᶜ → Line F d) (i : ↥Nᶜ) :
    Finset (Fin d → E) := ((linePoints (L i)).erase i.val).map (pointEmbedding φ d)

theorem puncturedLift_card {N : Finset (Fin d → F)} {L : ↥Nᶜ → Line F d} (h : Associated N L)
    (φ : F →+* E) (i : ↥Nᶜ) : (puncturedLift φ N L i).card=Fintype.card F-1 := by
  rw [puncturedLift,card_map,card_erase_of_mem (h i).1,linePoints_card]

theorem puncturedLift_onLine {N : Finset (Fin d → F)} (L : ↥Nᶜ → Line F d) (φ : F →+* E)
    (i : ↥Nᶜ) {x : Fin d → E} (hx : x∈puncturedLift φ N L i) : ∃ t,((L i).extend φ).atParam t=x := by
  obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
  obtain ⟨t,rfl⟩:=(mem_linePoints ..).mp (mem_of_mem_erase hy)
  exact ⟨φ t,funext (fun j ↦ by simp [Line.atParam,Line.extend,pointEmbedding])⟩

theorem puncturedLift_subset {N : Finset (Fin d → F)} {L : ↥Nᶜ → Line F d} (h : Associated N L)
    (φ : F →+* E) (i : ↥Nᶜ) : puncturedLift φ N L i ⊆ N.map (pointEmbedding φ d) :=
  Finset.map_subset_map.mpr (h i).2

theorem puncturedLift_room {N : Finset (Fin d → F)} {L : ↥Nᶜ → Line F d} (h : Associated N L)
    (φ : F →+* E) :
    (univ.biUnion (puncturedLift φ N L)).card+Fintype.card ↥Nᶜ ≤ Fintype.card F^d := by
  have sub : (univ.biUnion (puncturedLift φ N L)).card ≤ (N.map (pointEmbedding φ d)).card :=
    card_le_card (biUnion_subset.mpr (fun i _ ↦ puncturedLift_subset h φ i))
  rw [card_map] at sub
  have ct := N.card_compl_add_card
  simp only [Fintype.card_fun,Fintype.card_fin] at ct
  rw [Fintype.card_coe]
  omega

/-- In one dimension any line is the whole field, so at most one point is missing. -/
theorem weak_dimension_one (N : Finset (Fin 1 → F)) (h : IsWeakNikodym N) : Nᶜ.card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨l,_,rest⟩:=h x (mem_compl.mp hx)
  have all : linePoints l=univ := eq_univ_of_card _ (by simp [linePoints_card])
  by_contra ne
  exact (mem_compl.mp hy) (rest (mem_erase.mpr ⟨Ne.symm ne,by simp [all]⟩))

theorem univ_empty_witnesses : ∃ L : ↥(univ : Finset (Fin d → F))ᶜ → Line F d,
    Associated univ L ∧ Fintype.card ↥(univ : Finset (Fin d → F))ᶜ=0 := by
  have empty (i : ↥(univ : Finset (Fin d → F))ᶜ) : False := by simpa using i.property
  exact ⟨fun i ↦ (empty i).elim,fun i ↦ (empty i).elim,by simp⟩

omit [Fintype F] in
theorem Line.extend_comp (l : Line F d) (φ : F →+* E) (ψ : E →+* K) :
    (l.extend φ).extend ψ = l.extend (ψ.comp φ) := rfl

end
end Spread
