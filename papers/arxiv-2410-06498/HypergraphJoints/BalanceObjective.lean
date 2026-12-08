import HypergraphJoints.Multiplicity
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace HypergraphJoints.Pattern.Configuration
open Finset Filter Real
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r → Type*} [∀ i, Fintype (L i)] (C : Configuration K H P L)

def Used (p : P) (z : Σ i,L i) : Prop := ∃ T : C.Witness p, ∃ e : H.Class z.1, T.val ⟨z.1,e⟩ = z.2

/-- Definition 4.5. The two parts of a proper cut share a flat used at both endpoints. -/
def Connected : Prop := ∀ S : Finset P, S.Nonempty → S ≠ univ →
  ∃ p∈S, ∃ q∉S, ∃ z, C.Used p z ∧ C.Used q z

omit [Fintype P] [∀ i, Fintype (L i)] in
theorem Used.incident {p : P} {z : Σ i,L i} (used : C.Used p z) : C.point p ∈ C.flat z.1 z.2 := by
  obtain ⟨T,e,eq⟩ := used
  exact eq ▸ T.property.contains H L ⟨z.1,e⟩

def minProduct (σ : H.Edge → ℝ) (p : P) (x : (Σ i,L i) → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun T : C.Witness p => ∏ e, (x ⟨e.1,T.val e⟩)^(σ e)

omit [Fintype P]

theorem minProduct_le (σ : H.Edge → ℝ) (p : P) (x : (Σ i,L i) → ℝ) (T : C.Witness p) :
    C.minProduct σ p x ≤ ∏ e, (x ⟨e.1,T.val e⟩)^(σ e) := inf'_le _ (mem_univ T)

theorem exists_minProduct (σ : H.Edge → ℝ) (p : P) (x : (Σ i,L i) → ℝ) :
    ∃ T : C.Witness p, C.minProduct σ p x = ∏ e, (x ⟨e.1,T.val e⟩)^(σ e) := by
  obtain ⟨T,_,eq⟩ := exists_mem_eq_inf' univ_nonempty (fun T : C.Witness p => ∏ e, (x ⟨e.1,T.val e⟩)^(σ e))
  exact ⟨T,eq⟩

theorem minProduct_nonneg (σ : H.Edge → ℝ) (p : P) {x : (Σ i,L i) → ℝ} (hx : 0 ≤ x) :
    0 ≤ C.minProduct σ p x := le_inf' _ _ (fun _ _ => prod_nonneg (fun _ _ => rpow_nonneg (hx _) _))

theorem minProduct_mono {σ : H.Edge → ℝ} (sn : ∀e,0≤σ e) (p : P) {x y : (Σ i,L i) → ℝ}
    (hx : 0≤x) (le : x≤y) : C.minProduct σ p x ≤ C.minProduct σ p y := by
  obtain ⟨T,eq⟩ := C.exists_minProduct σ p y
  exact eq ▸ (C.minProduct_le σ p x T).trans (prod_le_prod (fun _ _ => rpow_nonneg (hx _) _)
    (fun e _ => rpow_le_rpow (hx _) (le _) (sn e)))

theorem minProduct_continuous {σ : H.Edge → ℝ} (sn : ∀e,0≤σ e) (p : P) :
    Continuous (C.minProduct σ p) := by
  apply Continuous.finset_inf'_apply
  intro T _
  exact continuous_finsetProd _ fun e _ => (continuous_rpow_const (sn e)).comp (continuous_apply _)

theorem minProduct_zero {σ : H.Edge → ℝ} (sp : ∀e,0<σ e) (p : P) {z : Σi,L i}
    (used : C.Used p z) {x : (Σi,L i)→ℝ} (nn : 0≤x) (zero : x z=0) : C.minProduct σ p x=0 := by
  obtain ⟨T,e,eq⟩ := used
  have h := C.minProduct_le σ p x T
  have van : (x ⟨z.1,T.val ⟨z.1,e⟩⟩)^(σ ⟨z.1,e⟩)=0 := by simp [eq,zero,zero_rpow (sp _).ne']
  rw [prod_eq_zero (mem_univ ⟨z.1,e⟩) van] at h
  exact h.antisymm (C.minProduct_nonneg _ _ nn)

def scaled (x : (Σ i,L i)→ℝ) (z : Σ i,L i) := x z / ((H.dim z.1).factorial : ℝ)

/-- The positive secondary factor detects a drop of any rank when several tuples attain
the same minimum. Its coefficient tends to zero in the limiting equalization. -/
def score (σ : H.Edge→ℝ) (W : P→ℝ) (p : P) (t : ℝ) (x : (Σi,L i)→ℝ) :=
  (C.minProduct σ p (scaled (H:=H) x)/W p) * (1+t*∑ z,x z)

theorem score_continuous {σ : H.Edge→ℝ} (sn : ∀e,0≤σ e) (W : P→ℝ) (p : P) :
    Continuous (fun y : ℝ × ((Σ i,L i)→ℝ) => C.score σ W p y.1 y.2) := by
  unfold score
  exact (((C.minProduct_continuous sn p).comp (continuous_pi (fun z =>
    ((continuous_apply z).comp continuous_snd).div_const _))).div_const _).mul
    (continuous_const.add (continuous_fst.mul (continuous_finsetSum _ (fun z _ => (continuous_apply z).comp continuous_snd))))

theorem score_nonneg (σ : H.Edge→ℝ) (W : P→ℝ) (p : P) (wp : 0≤W p) {t : ℝ} (tp : 0≤t)
    {x : (Σi,L i)→ℝ} (nn : 0≤x) : 0≤C.score σ W p t x := by
  apply mul_nonneg (div_nonneg (C.minProduct_nonneg σ p (fun z => div_nonneg (nn z) (by positivity))) wp)
  exact add_nonneg zero_le_one (mul_nonneg tp (sum_nonneg (fun z _ => nn z)))

theorem score_mono {σ : H.Edge→ℝ} (sn : ∀e,0≤σ e) (W : P→ℝ) (p : P) (wp : 0≤W p)
    {t : ℝ} (tn : 0≤t) {x y : (Σi,L i)→ℝ} (nn : 0≤x) (le : x≤y) : C.score σ W p t x ≤ C.score σ W p t y := by
  have sx : 0≤scaled (H:=H) x := fun z => div_nonneg (nn z) (by positivity)
  have xy : scaled (H:=H) x ≤ scaled (H:=H) y := fun z => div_le_div_of_nonneg_right (le z) (by positivity)
  exact mul_le_mul (div_le_div_of_nonneg_right (C.minProduct_mono sn p sx xy) wp)
    (add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => le z)) tn) _)
    (add_nonneg zero_le_one (mul_nonneg tn (sum_nonneg (fun z _ => nn z))))
    (div_nonneg (C.minProduct_nonneg σ p (sx.trans xy)) wp)

theorem score_rigid {σ : H.Edge→ℝ} (sn : ∀e,0≤σ e) (W : P→ℝ) (p : P) (wp : 0<W p)
    {t : ℝ} (tp : 0<t) {x y : (Σi,L i)→ℝ} (nn : 0≤x) (le : x≤y)
    (pos : 0<C.score σ W p t y) (same : C.score σ W p t x=C.score σ W p t y) : x=y := by
  by_contra different
  obtain ⟨z,hz⟩ := Function.ne_iff.mp different
  have less := sum_lt_sum (s:=univ) (fun z _ => le z) ⟨z,mem_univ _,(le z).lt_of_ne hz⟩
  have sx : 0≤scaled (H:=H) x := fun z => div_nonneg (nn z) (by positivity)
  have xy : scaled (H:=H) x ≤ scaled (H:=H) y := fun z => div_le_div_of_nonneg_right (le z) (by positivity)
  have a := div_le_div_of_nonneg_right (C.minProduct_mono sn p sx xy) wp.le
  have ypos : 0 < C.minProduct σ p (scaled (H:=H) y)/W p := by
    apply pos_of_mul_pos_left pos
    exact add_nonneg zero_le_one (mul_nonneg tp.le (sum_nonneg (fun z _ => (nn z).trans (le z))))
  apply same.not_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (add_nonneg zero_le_one
    (mul_nonneg tp.le (sum_nonneg (fun z _ => nn z)))))
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left less tp) _) ypos

end
end HypergraphJoints.Pattern.Configuration
