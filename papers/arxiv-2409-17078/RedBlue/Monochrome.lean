import RedBlue.MonochromeGeometry
import ConvexHoles.Perturbation

namespace RedBlue.Monochrome
open ConvexHoles Finset Filter
open scoped Classical Topology
noncomputable section

private def angle {n : ℕ} (i : Fin n) : ℝ := 2*Real.pi*i.val / n

/-- The outer regular n-gon in the construction on page 2. -/
def vertex {n : ℕ} (i : Fin n) : Point :=
  WithLp.toLp 2 ![Real.cos (angle i), Real.sin (angle i)]

private theorem vertex_unit {n : ℕ} (i : Fin n) : squareRadius (vertex i) = 1 := by
  change Real.cos _ ^2 + Real.sin _ ^2 = 1
  linarith [Real.sin_sq_add_cos_sq (angle i)]

private theorem vertex_inj (n : ℕ) : Function.Injective (@vertex n) := by
  intro i j eq
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have range_ (k : Fin n) : 0≤angle k ∧ angle k<2*Real.pi := by
    have hk : (k.val : ℝ)<n := by exact_mod_cast k.isLt
    dsimp [angle]
    exact ⟨by positivity,(div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left hk (by positivity))⟩
  have hi := range_ i
  have hj := range_ j
  have hc : Real.cos (angle i) = Real.cos (angle j) := congrArg (fun p : Point => p 0) eq
  have hs : Real.sin (angle i) = Real.sin (angle j) := congrArg (fun p : Point => p 1) eq
  have eq1 : Real.cos (angle i-angle j)=1 := by
    rw [Real.cos_sub,hc,hs]
    nlinarith [Real.sin_sq_add_cos_sq (angle j)]
  have eqAng := (Real.cos_eq_one_iff_of_lt_of_lt (x:=angle i-angle j) (by linarith) (by linarith)).mp eq1
  have eqa := sub_eq_zero.mp eqAng
  unfold angle at eqa
  have ii := (div_left_inj' hn.ne').mp eqa
  have same := (mul_right_injective₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity)) ii
  apply Fin.ext
  exact_mod_cast same

private theorem perturb_labels {I : Type*} [Fintype I] (p : I → Point) :
    ∃ g : I ↪ Point, GeneralPosition (univ.map g) ∧ PreservesInterior p g := by
  obtain ⟨s,sp,within⟩ := Metric.mem_nhds_iff.mp (eventually_preservesInterior p)
  obtain ⟨g,gp,near⟩ := general_position_approximation (by decide : 0<2) p sp
  exact ⟨g,gp,within ((dist_pi_lt_iff sp).mpr near)⟩

/-- There are disjoint color classes of size n in general position in which
every all-red triangle contains a blue point in its interior. First contract
a second copy of the regular polygon, then perturb the labeled points while
preserving all strict interior witnesses. -/
theorem no_empty_red_triangle (n : ℕ) :
    ∃ R B : Finset Point, R.card = n ∧ B.card = n ∧ Disjoint R B ∧ GeneralPosition (R∪B) ∧
      ∀ A ⊆ R, A.card=3 → ∃ b∈B, b∈convInterior (A:Set Point) := by
  classical
  let p : Fin n → Point := vertex
  have all_e : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      ∃ z, (1-e) • p z ∈ convInterior ({p i,p j,p k}:Set Point) := by
    simp only [Filter.eventually_all]
    intro i j k ij ik jk
    exact inward_triple p (vertex_inj n) vertex_unit ij ik jk
  have ep : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
  have small_radius : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e ∧ e<1 :=
    ep.and ((gt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨e,_,small⟩ := (small_radius.and all_e).exists
  let I := Fin n ⊕ Fin n
  let layout : I → Point := Sum.elim p (fun i => (1-e) • p i)
  obtain ⟨g,gp,pres⟩ := perturb_labels layout
  let r (i : Fin n) := g (Sum.inl i)
  let b (i : Fin n) := g (Sum.inr i)
  let R := univ.image r
  let B := univ.image b
  have ri : Function.Injective r := g.injective.comp Sum.inl_injective
  have bi : Function.Injective b := g.injective.comp Sum.inr_injective
  have all_ : R ∪ B = univ.map g := by
    ext x
    simp only [R,B,mem_union,mem_image,Finset.mem_map,mem_univ,true_and]
    constructor
    · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
      · exact ⟨Sum.inl a,rfl⟩
      · exact ⟨Sum.inr a,rfl⟩
    · rintro ⟨a,rfl⟩
      rcases a with i|j
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,rfl⟩
  refine ⟨R,B,by simp [R,card_image_of_injective _ ri],by simp [B,card_image_of_injective _ bi],
    Finset.disjoint_left.mpr ?_,all_ ▸ gp,?_⟩
  · intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,h⟩ := mem_image.mp hy
    exact Sum.inr_ne_inl (g.injective h)
  · intro A sub sz
    obtain ⟨x,y,w,xy,xw,yw,rfl⟩ := card_eq_three.mp sz
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub (show x ∈ ({x,y,w}:Finset Point) by simp))
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub (show y ∈ ({r i,y,w}:Finset Point) by simp))
    obtain ⟨k,_,rfl⟩ := mem_image.mp (sub (show w ∈ ({r i,r j,w}:Finset Point) by simp))
    obtain ⟨z,inside⟩ := small i j k (fun h => xy (congrArg r h))
      (fun h => xw (congrArg r h)) (fun h => yw (congrArg r h))
    let L : Finset I := {Sum.inl i,Sum.inl j,Sum.inl k}
    have start : layout (Sum.inr z) ∈ convInterior (layout '' (L:Set I)) := by
      simpa [L,layout,Set.image_insert_eq,Set.image_singleton] using inside
    refine ⟨b z,mem_image_of_mem _ (mem_univ _),?_⟩
    simpa [L,r,b,Set.image_insert_eq,Set.image_singleton] using pres L (Sum.inr z) start

end
end RedBlue.Monochrome
