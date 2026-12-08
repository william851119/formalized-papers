import TightJoints.GeometryBound
import TightJoints.CopySampling
import TightJoints.WeightedStatement

namespace TightJoints.Varieties
open Curves Multiplicity Multiplicity.Copies SetTheory Finset Module
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d r : ℕ}

private def markEquiv (a : L→ℕ) (e : Finset L) (f : Sample a) :
    ↥e ≃ ↥(e.map (select a f)) := Equiv.ofBijective
  (fun l=>⟨select a f l.val,mem_map_of_mem _ l.property⟩)
  ⟨fun _ _ eq=>Subtype.ext ((select a f).injective (congrArg Subtype.val eq)),fun l=>by
    obtain ⟨v,h,eq⟩ := mem_map.mp l.property
    exact ⟨⟨v,h⟩,Subtype.ext eq⟩⟩

omit [Fintype L] in
private theorem copied_joint (W : L→Variety K d) (point : Point d K) (e : Finset L)
    (joint : IsJoint W point e) (a : L→ℕ) (f : Sample a) :
    IsJoint (fun l : Label a=>W l.1) point (e.map (select a f)) := by
  obtain ⟨b,test⟩ := joint
  let idx : (Σ l : ↥e,Fin (W l.val).dim) ≃
      (Σ l : ↥(e.map (select a f)),Fin (W l.val.1).dim) :=
    Equiv.sigmaCongr (markEquiv a e f) fun _=>Equiv.refl _
  refine ⟨b.reindex idx,?_⟩
  intro l
  obtain ⟨v,rfl⟩ := (markEquiv a e f).surjective l
  obtain ⟨h,sm,tg⟩ := test v
  refine ⟨h,sm,fun j=>?_⟩
  rw [Basis.reindex_apply]
  have eq : idx ⟨v,j⟩=⟨markEquiv a e f v,j⟩ := rfl
  rw [←eq,Equiv.symm_apply_apply]
  exact tg j

omit [Fintype L] in
private theorem copied_count (color : L→Fin r) (e : Finset L) (a : L→ℕ) (f : Sample a) (i : Fin r) :
    ((e.map (select a f)).filter (fun l=>color l.1=i)).card=(e.filter (fun l=>color l=i)).card := by
  rw [filter_map,card_map]
  apply congrArg card
  ext l
  simp [select]

private theorem degree_copies (W : L→Variety K d) (color : L→Fin r) (a : L→ℕ) (i : Fin r) :
    (degreeSum (fun l : Label a=>W l.1) (fun l=>color l.1) i:ℝ)=
      ∑ l∈univ.filter (fun l=>color l=i),(a l:ℝ)*(W l).degree := by
  simp only [degreeSum,Nat.cast_sum,sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro l _
  by_cases h : color l=i <;> simp [h]

variable {k m : Fin r→ℕ} {K P L : Type} [Field K] [Fintype P] [Fintype L]

theorem weighted_integer (large : 1<order m) (mp : ∀i,0<m i)
    (point : P→Point (dimension k m) K) (inj : Function.Injective point)
    (W : L→Variety K (dimension k m)) (color : L→Fin r) (dim : ∀ l,(W l).dim=k (color l))
    (marks : P→Finset L) (marked : ∀ p,marks p∈edgesAt W color m (point p))
    (a : L→ℕ) (pos : ∀l,0<a l) :
    (∑ p,(∏ l∈marks p,(a l:ℝ))^(((order m:ℝ)-1)⁻¹)) ≤
    sharpConstant (dimension k m) (order m) k m *
      (∏ i,(∑ l∈univ.filter (fun l=>color l=i),(a l:ℝ)*(W l).degree)^(m i))^(((order m:ℝ)-1)⁻¹) := by
  let V (l : Label a) := W l.1
  let c (l : Label a) := color l.1
  let G (p : P) := edgesAt V c m (point p)
  have edge (p) (f : Sample a) : (marks p).map (select a f)∈G p := by
    obtain ⟨jt,ct⟩ := (mem_edgesAt ..).mp (marked p)
    exact (mem_edgesAt ..).mpr ⟨copied_joint W _ _ jt a f,fun i=>(copied_count color _ a f i).trans (ct i)⟩
  have live (p) : Nonempty (G p) := ⟨⟨_,edge p (fun l=>⟨0,pos l⟩)⟩⟩
  let s := order m
  have hs : (1:ℝ)<s := by exact_mod_cast large
  have lower (p) : (∏ l∈marks p,(a l:ℝ))^(((s:ℝ)-1)⁻¹) ≤
      jointWeight s (@entropyMultiplicity (Label a) _ (G p) (live p) s) := by
    letI := live p
    let A := ∏ l∈marks p,(a l:ℝ)
    have h := product_le a pos (edge p) s
    have hA : 0≤A := prod_nonneg fun l _=>Nat.cast_nonneg _
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg hA _) h (div_nonneg (Nat.cast_nonneg s) (sub_nonneg.mpr hs.le))
    have ex : (s:ℝ)⁻¹*((s:ℝ)/((s:ℝ)-1))=((s:ℝ)-1)⁻¹ := by
      field_simp [(zero_lt_one.trans hs).ne',(sub_pos.mpr hs).ne']
    simpa only [jointWeight,←Real.rpow_mul hA,ex] using h'
  have bound := (entropy_upper (k:=k) large mp).2 K P (Label a) point inj V c (fun l=>dim l.1) live
  apply (sum_le_sum (fun p _=>lower p)).trans
  simpa only [if_true,V,c,degree_copies] using bound

end
end TightJoints.Varieties
