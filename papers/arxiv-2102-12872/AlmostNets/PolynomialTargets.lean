import AlmostNets.TargetFibers
import AlmostNets.HighSampling

namespace AlmostNets
open Polynomial Finset
open scoped Classical
noncomputable section
variable {q d t : ℕ} [Fact q.Prime]
variable (p : Fin d → Radix q t) (hp : CoprimeRadices p)

/-- Claim 1 counts the actual sets of polynomial multipliers, with the four
parameters per coordinate given by the two small polynomials and two endpoints. -/
def multiplierFamily : Finset (Set (Poly q)) :=
  univ.image (fun c : Descriptor q t d => {g | accepts p c g})

theorem multiplierFamily_card : (multiplierFamily p).card≤q^(4*(d*t)) := by
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,descriptor_card]

theorem multiplierSet_mem (B : BasicBox q d) :
    {g | radicalPoint p (goodA p hp B+g*goodD p B) ∈ B.carrier} ∈ multiplierFamily p := by
  apply Finset.mem_image.mpr
  refine ⟨boxDescriptor p hp B,Finset.mem_univ _,?_⟩
  exact Set.ext fun g => (boxDescriptor_spec p hp B g).symm

def targetCandidates (n : ℕ) : Finset (Finset (Poly q)) :=
  ((possibleTypes q n (d*t)).product (univ : Finset (Descriptor q t d))).image
    (fun z => compressedTarget p n z.1 z.2)

def targetFamily (n : ℕ) : Finset (Finset (Poly q)) :=
  (targetCandidates p n).filter fun Y => ∃ B : BasicBox q d, B.level=n ∧ Y=boxTarget p hp B n

theorem targetFamily_card (n : ℕ) : (targetFamily p hp n).card≤q^(8*(d*t)) := by
  calc
    _ ≤ (targetCandidates p n).card := Finset.card_filter_le ..
    _ ≤ _ := Finset.card_image_le
    _ = (possibleTypes q n (d*t)).card*q^(4*(d*t)) := by
      rw [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,descriptor_card]
    _ ≤ q^(4*(d*t))*q^(4*(d*t)) := Nat.mul_le_mul_right _ (possibleTypes_card ..)
    _ = _ := by rw [←pow_add]; congr 1; omega

theorem boxTarget_mem (ht : 0<t) {n : ℕ} (B : BasicBox q d) (hn : B.level=n) :
    boxTarget p hp B n∈targetFamily p hp n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_,B,hn,rfl⟩
  obtain ⟨a,b,_⟩ := box_degrees p hp B ht hn
  exact ⟨(boxType p hp B n,boxDescriptor p hp B),Finset.mem_product.mpr
    ⟨truncatedType_mem _ _ (a.trans_le b) b,Finset.mem_univ _⟩,rfl⟩

include hp in
theorem polynomial_sampling_inputs (hd : 0<d) (ht : 0<t) {n : ℕ} (high : 2*(d*t)≤n) :
    ∃ C : Finset (Finset (Poly q)), C.card≤q^(8*(d*t)) ∧
    (∀ Y∈C, Y⊆boundedPolys q (n+d*t) ∧ Y.card=q^(d*t) ∧
      ∃ A D : Poly q, D≠0 ∧ n-d*t≤D.natDegree ∧ ∀ u∈Y, ∃ g,u=A+g*D) ∧
    (∀ B : BasicBox q d, B.level=n → ∃ Y∈C, ∀ h∈boundedPolys q (n+d*t),
      markedCount B (fun u : ↥(boundedPolys q (n-d*t)) => radicalPoint p (h+u.val))=
      (blockHits (boundedPolys q (n-d*t)) Y h).card) ∧
    (∀ B : BasicBox q d,B.level=n-2*(d*t) → ∀ h∈boundedPolys q (n+d*t),
      markedCount B (fun u : ↥(boundedPolys q (n-d*t)) => radicalPoint p (h+u.val))=q^(d*t)) := by
  refine ⟨targetFamily p hp n,targetFamily_card p hp n,?_,?_,?_⟩
  · intro Y hY
    obtain ⟨B,hn,rfl⟩ := (Finset.mem_filter.mp hY).2
    obtain ⟨nz,deg⟩ := boxType_second p hp B ht hd hn
    refine ⟨Finset.filter_subset ..,boxTarget_card p hp B ht hd hn high,
      (boxType p hp B n).1,(boxType p hp B n).2,nz,deg.symm ▸ (box_degrees p hp B ht hn).2.2,?_⟩
    intro u hu
    obtain ⟨g,_,eq⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨g,eq⟩
  · intro B hn
    refine ⟨boxTarget p hp B n,boxTarget_mem p hp ht B hn,?_⟩
    intro h hh
    exact (Fintype.card_subtype _).symm.trans
      (true_compressed_count p hp B ht hd hn high le_rfl (by omega) h hh)
  · intro B hn h _
    exact (Fintype.card_subtype _).symm.trans (coarse_box_count p hp ht high B hn h)

end
end AlmostNets
