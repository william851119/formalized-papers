import ConvexHoles.SignatureFourteen
import ConvexHoles.WedgeGeometry

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The two signs determine membership in the convex sector between a pair of
counterclockwise rays. This version includes boundary rays and the apex. -/
theorem mem_wedge_iff_sides {c u v p : Space 2} (ori : 0<planarOrientation c u v) :
    p∈planarWedge c u v ↔ 0≤planarOrientation c u p ∧ 0≤planarOrientation c p v := by
  constructor
  · rintro ⟨r,s,hr,hs,rfl⟩
    have a : planarOrientation c u (c+r • (u-c)+s • (v-c))=s*planarOrientation c u v := by
      simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    have b : planarOrientation c (c+r • (u-c)+s • (v-c)) v=r*planarOrientation c u v := by
      simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    exact ⟨a ▸ mul_nonneg hs ori.le,b ▸ mul_nonneg hr ori.le⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨planarOrientation c p v/planarOrientation c u v,planarOrientation c u p/planarOrientation c u v,
      div_nonneg h₂ ori.le,div_nonneg h₁ ori.le,?_⟩
    ext k
    change p k=c k+(planarOrientation c p v/planarOrientation c u v)*(u k-c k)+
      (planarOrientation c u p/planarOrientation c u v)*(v k-c k)
    field_simp [ori.ne']
    have options : k=0 ∨ k=1 := by fin_cases k <;> decide
    rcases options with rfl|rfl <;> unfold planarOrientation <;> ring

theorem wedge_linear_image_iff (E : Space 2 ≃ₗ[ℝ] Space 2) (p c u v : Space 2) :
    E p∈planarWedge (E c) (E u) (E v) ↔ p∈planarWedge c u v := by
  constructor
  · rintro ⟨r,s,hr,hs,eq⟩
    exact ⟨r,s,hr,hs,E.injective (by simpa using eq)⟩
  · rintro ⟨r,s,hr,hs,rfl⟩
    exact ⟨r,s,hr,hs,by simp⟩

theorem wedge_swap (c u v : Space 2) : planarWedge c u v=planarWedge c v u := by
  ext x
  constructor <;> rintro ⟨r,s,hr,hs,eq⟩ <;> exact ⟨s,r,hs,hr,by rw [eq]; abel⟩

/-- For a fourth point of a configuration in general position the weak tests
are equivalent to two Boolean signs. -/
theorem mem_wedge_iff_signs {V : Finset (Space 2)} (gp : GeneralPosition V) {c u v p : Space 2}
    (cv : c∈V) (uv : u∈V) (vv : v∈V) (pv : p∈V) (cu : c≠u) (cw : c≠v)
    (cp : c≠p) (up : u≠p) (vp : v≠p) (ori : tripleSign c u v=true) :
    p∈planarWedge c u v ↔ tripleSign c u p=true ∧ tripleSign c p v=true := by
  simp only [tripleSign,decide_eq_true_eq] at ori ⊢
  rw [mem_wedge_iff_sides ori]
  have one := orientation_nonzero gp cv uv pv cu cp up
  have two := orientation_nonzero gp cv pv vv cp cw vp.symm
  exact and_congr ⟨fun h => h.lt_of_ne one.symm,le_of_lt⟩ ⟨fun h => h.lt_of_ne two.symm,le_of_lt⟩

def InSector {ι : Type*} (σ : ι→ι→ι→Bool) (c u v p : ι) : Prop := σ c u p=true ∧ σ c p v=true

/-- A convex sector of the rotation around a left vertex. No other left
label may lie strictly between its two boundary rays. -/
def LeftSector {l r : ℕ} (σ : Fin (l+r)→Fin (l+r)→Fin (l+r)→Bool) (c u v : Fin (l+r)) : Prop :=
  c.val<l ∧ u.val<l ∧ v.val<l ∧ σ c u v=true ∧
    ∀a : Fin (l+r),a.val<l → a≠c → a≠u → a≠v → ¬InSector σ c u v a

def ThreeInSector {l r : ℕ} (σ : Fin (l+r)→Fin (l+r)→Fin (l+r)→Bool) (c u v : Fin (l+r)) : Prop :=
  ∃ x y z : Fin (l+r),l ≤ x.val ∧ l ≤ y.val ∧ l ≤ z.val ∧ x≠y ∧ x≠z ∧ y≠z ∧
    InSector σ c u v x ∧ InSector σ c u v y ∧ InSector σ c u v z

/-- Every off-boundary point of the two colors is in a common convex sector
based at c whose two boundary points are left labels. For a convex left
side this encodes emptiness of c's reflex wedge. -/
def OneSector {l r : ℕ} (σ : Fin (l+r)→Fin (l+r)→Fin (l+r)→Bool) (c : Fin (l+r)) : Prop :=
  ∃ u v : Fin (l+r),u.val<l ∧ v.val<l ∧ σ c u v=true ∧
    ∀x : Fin (l+r),x≠c → x≠u → x≠v → InSector σ c u v x

/-- Finite search primitive for ABH Lemmas 15–17. The two flags encode
precisely the additional left-convexity and empty-reflex-sector hypotheses. -/
def FiniteWedgeBound (l r : ℕ) (convexLeft oneSector : Bool) : Prop :=
  ∀ σ : Fin (l+r)→Fin (l+r)→Fin (l+r)→Bool,SortedPacketConstraints σ →
    (convexLeft=true → ¬LeftTriangleWitness (l:=l) (r:=r) (extendSigns σ)) →
    ∀ c u v : Fin (l+r),LeftSector (l:=l) (r:=r) (extendSigns σ) c u v →
      (oneSector=true → OneSector (l:=l) (r:=r) (extendSigns σ) c) →
      ThreeInSector (l:=l) (r:=r) (extendSigns σ) c u v →
      ∃ w : Fin 5 ↪ Fin (l+r),CrossesColorCut (l:=l) (r:=r) w ∧ FiveCycleCertificate (extendSigns σ) w

end
end ConvexHoles
