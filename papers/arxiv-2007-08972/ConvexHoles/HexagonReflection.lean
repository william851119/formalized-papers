import ConvexHoles.HexagonLayersData
import ConvexHoles.SignatureTransport
import Mathlib.Data.Fin.Rev

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Interchanging the plane coordinates negates each oriented area. -/
def mirror : Pt ≃ₗ[ℝ] Pt where
  toFun p := WithLp.toLp 2 ![p 1,p 0]
  invFun p := WithLp.toLp 2 ![p 1,p 0]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' c a := by ext i; fin_cases i <;> rfl

@[simp] theorem mirror_twice (x : Pt) : mirror (mirror x)=x := mirror.left_inv x
theorem mirror_orient (p q r : Pt) :
    planarOrientation (mirror p) (mirror q) (mirror r)=planarOrientation r q p := by
  change (q 1-p 1)*(r 0-p 0)-(q 0-p 0)*(r 1-p 1)=_
  unfold planarOrientation; ring

def reflected (V : Finset Pt) := V.image mirror
@[simp] theorem mem_reflected {x : Pt} {V : Finset Pt} : mirror x∈reflected V ↔ x∈V :=
  ⟨fun h => by
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact mirror.injective e ▸ hy,
   mem_image_of_mem _⟩
@[simp] theorem card_reflected (V : Finset Pt) : (reflected V).card=V.card :=
  card_image_of_injective _ mirror.injective
@[simp] theorem reflected_twice (V : Finset Pt) : reflected (reflected V)=V := by
  ext x; have := mem_reflected (x:=mirror x) (V:=reflected V); simpa only [mirror_twice,mem_reflected] using this

theorem mem_reflected_hull {x : Pt} {A : Finset Pt} :
    mirror x∈convexHull ℝ (reflected A:Set Pt) ↔ x∈convexHull ℝ (A:Set Pt) := by
  change _∈convexHull ℝ (A.image mirror:Set Pt) ↔ _
  rw [coe_image]
  change mirror x∈convexHull ℝ (mirror.toLinearMap '' (A:Set Pt)) ↔ _
  rw [←mirror.toLinearMap.image_convexHull]
  exact mirror.injective.mem_set_image

theorem reflected_layer (U : Finset Pt) : layer (reflected U)=reflected (layer U) := by
  have h : mirror '' (convexHull ℝ (U:Set Pt)).extremePoints ℝ =
      (convexHull ℝ (reflected U:Set Pt)).extremePoints ℝ := by
    rw [image_extremePoints]
    congr 1
    change mirror '' convexHull ℝ (U:Set Pt)=convexHull ℝ (U.image mirror:Set Pt)
    rw [coe_image]; exact mirror.toLinearMap.image_convexHull _
  ext y
  obtain ⟨x,rfl⟩ := mirror.surjective y
  simp only [layer,mem_filter,mem_reflected,←h,mirror.injective.mem_set_image]

theorem reflected_core (U : Finset Pt) : core (reflected U)=reflected (core U) := by
  ext y
  obtain ⟨x,rfl⟩ := mirror.surjective y
  simp only [core,mem_sdiff,reflected_layer,mem_reflected]

theorem reflected_extra (V A : Finset Pt) :
    Valtr.extra (reflected V) (reflected A)=reflected (Valtr.extra V A) := by
  ext y
  obtain ⟨x,rfl⟩ := mirror.surjective y
  simp only [Valtr.extra_mem,mem_reflected,mem_reflected_hull]

theorem reflected_subset {A B : Finset Pt} (ab : A⊆B) : reflected A⊆reflected B := image_subset_image ab
theorem mirrored_hole {V A : Finset Pt} : IsHole (reflected V) (reflected A) ↔ IsHole V A :=
  isHole_linear_image_iff mirror V A

theorem reflected_minimal {V A : Finset Pt} (h : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
    (Valtr.extra V A).card≤(Valtr.extra V Z).card) :
    ∀Z⊆reflected V,Z.card=(reflected A).card → ConvexPosition Z →
      (Valtr.extra (reflected V) (reflected A)).card≤(Valtr.extra (reflected V) Z).card := by
  intro Z zv size pos
  let T := reflected Z
  have eq : Z=reflected T := (reflected_twice Z).symm
  rw [eq,reflected_extra,reflected_extra,card_reflected,card_reflected]
  exact h T (reflected_twice V ▸ reflected_subset zv) (by simpa [T] using size)
    ((convexPosition_linear_image_iff mirror Z).mpr pos)

theorem reflected_no_hex {V : Finset Pt} (no : ∀H : Finset Pt,H.card=6 → ¬IsHole V H) :
    ∀H : Finset Pt,H.card=6 → ¬IsHole (reflected V) H := by
  intro H num hole
  have h : IsHole (reflected V) (reflected (reflected H)) := by rwa [reflected_twice]
  exact no _ ((card_reflected H).trans num) (mirrored_hole.mp h)

def mirroredList {n : ℕ} (p : Fin n ↪ Pt) : Fin n ↪ Pt :=
  ⟨fun i => mirror (p i.rev),fun _ _ e => Fin.rev_inj.mp (p.injective (mirror.injective e))⟩

private theorem list_image {n : ℕ} (p : Fin n ↪ Pt) :
    univ.image (mirroredList p)=reflected (univ.image p) := by
  ext y
  obtain ⟨x,rfl⟩ := mirror.surjective y
  rw [mem_reflected]
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,eq⟩; exact ⟨i.rev,mirror.injective eq⟩
  · rintro ⟨i,rfl⟩; exact ⟨i.rev,by simp [mirroredList]⟩

theorem reflected_fan {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d) :
    LayeredFan (reflected V) (reflected U) (mirroredList B) (mirroredList C) (mirror d) := by
  have turns {n : ℕ} (p : Fin n ↪ Pt) (pos : PositiveTurns p) : PositiveTurns (mirroredList p) := by
    intro i j k ij jk; change 0<planarOrientation (mirror _) (mirror _) (mirror _)
    rw [mirror_orient]; exact pos k.rev j.rev i.rev (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)
  refine ⟨generalPosition_linear_image mirror V h.gp,⟨reflected_subset h.island.1,?_⟩,h.bs,h.cs,?_,?_,turns _ h.bt,turns _ h.ct,?_⟩
  · intro y yv yh
    obtain ⟨x,rfl⟩ := mirror.surjective y
    exact mem_reflected.mpr (h.island.2 x (mem_reflected.mp yv) (mem_reflected_hull.mp yh))
  · rw [list_image,h.bi,reflected_layer]
  · rw [list_image,h.ci,reflected_core,reflected_layer]
  · rw [reflected_core,reflected_core,mem_reflected]; exact h.dc

theorem successor_rev {n : ℕ} [NeZero n] (i : Fin n) : successor (successor i).rev=i.rev := by
  have value (k : Fin n) : (successor k).val = if k.val+1<n then k.val+1 else 0 := by
    unfold successor
    split <;> simp_all
  apply Fin.ext
  simp only [value,Fin.val_rev]
  have hi := i.isLt
  split_ifs <;> omega

end
end ConvexHoles.Hexagon
