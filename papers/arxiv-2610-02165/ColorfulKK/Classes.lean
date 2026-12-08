import ColorfulKK.ExactRows
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def parts : Finset (Finset V) := univ.image (fiber G 0)

def part (v : V) := if h : ∃a : Ω G,G.vertex 0 a=v then fiber G 0 h.choose else ∅

theorem part_vertex (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr) (a : Ω G) :
    part G (G.vertex 0 a)=fiber G 0 a := by
  have ex : ∃b : Ω G,G.vertex 0 b=G.vertex 0 a := ⟨a,rfl⟩
  rw [part,dif_pos ex]
  exact first_fiber_constant G ne E ex.choose_spec

theorem on_part (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr)
    {s : Finset V} (hs : s∈parts G) {v : V} (hv : v∈s) :
    part G v=s ∧ ∃a : Ω G,G.vertex 0 a=v ∧ fiber G 0 a=s := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  obtain ⟨b,eq,vv⟩ := (mem_fiber ..).mp hv
  have cell : fiber G 0 a=fiber G 0 b := by
    unfold fiber completions; rw [eq]
  refine ⟨?_,b,vv,cell.symm⟩
  rw [←vv,part_vertex G ne E b,cell]

theorem parts_disjoint (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr) :
    ((parts G : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  intro s hs t ht diff
  exact disjoint_left.mpr (fun v hv hw=>diff ((on_part G ne E hs hv).1.symm.trans (on_part G ne E ht hw).1))

theorem apex_in_fiber (a : Ω G) : G.vertex 0 a∈fiber G 0 a := (mem_fiber ..).mpr ⟨a,rfl,rfl⟩

theorem covered (ne : Nonempty (Ω G)) : (parts G).biUnion id=support (marginal G ne) := by
  ext v
  constructor
  · intro h
    obtain ⟨s,hs,hv⟩ := mem_biUnion.mp h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hs
    obtain ⟨b,_,vb⟩ := (mem_fiber ..).mp hv
    exact (mem_support ..).mpr ((push_mass_pos_iff ..).mpr ⟨b,vb,apex_positive G ne b⟩)
  · intro h
    obtain ⟨a,rfl,_⟩ := (push_mass_pos_iff ..).mp ((mem_support ..).mp h)
    exact mem_biUnion.mpr ⟨fiber G 0 a,mem_image_of_mem _ (mem_univ a),apex_in_fiber G a⟩

theorem part_probability (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr)
    {B : Finset V} (member : B∈parts G) (v : V) (hv : v∈B) :
    (marginal G ne).mass v=(fullWeights G (Ordered.law ne)).mass 0/(B.card:ℝ) := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp member
  exact marginal_on_fiber G ne E a 0 hv

theorem part_weight (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr)
    {B : Finset V} (member : B∈parts G) :
    ∑v∈B,(marginal G ne).mass v=(fullWeights G (Ordered.law ne)).mass 0 := by
  have hit : B.Nonempty := by obtain ⟨a,_,rfl⟩ := mem_image.mp member; exact completions_nonempty ..
  calc
    _ = ∑_v∈B,(fullWeights G (Ordered.law ne)).mass 0/(B.card:ℝ) := sum_congr rfl (part_probability G ne E member)
    _ = _ := by simp [nsmul_eq_mul,div_eq_inv_mul,(Nat.cast_pos.mpr (card_pos.mpr hit) : (0:ℝ)<B.card).ne']

theorem parts_card (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr) :
    (parts G).card=(r-1)^2 := by
  let μ := marginal G ne
  have mass : ∑v∈support μ,μ.mass v=1 := by
    rw [←μ.total]
    apply sum_subset (subset_univ _)
    intro v _ off
    exact le_antisymm (le_of_not_gt (fun p=>off ((mem_support ..).mpr p))) (μ.nonneg v)
  rw [←covered G ne,sum_biUnion (parts_disjoint G ne E)] at mass
  have eq : ∑s∈parts G,∑v∈s,μ.mass v=∑_s∈parts G,(fullWeights G (Ordered.law ne)).mass 0 :=
    sum_congr rfl (fun _ hs=>part_weight G ne E hs)
  simp only [id_eq] at mass
  rw [eq,sum_const,nsmul_eq_mul,E.first] at mass
  have castR : (3:ℝ)≤r := by exact_mod_cast hr
  have pos : (0:ℝ)<(r:ℝ)-1 := by linarith
  have right : ((parts G).card:ℝ)=((r:ℝ)-1)^2 := by field_simp at mass; linarith
  exact_mod_cast (show ((parts G).card:ℝ)=((r-1:ℕ):ℝ)^2 by simpa only [Nat.cast_sub (show 1≤r by omega),Nat.cast_one] using right)

def cellLaw (ne : Nonempty (Ω G)) (x : V) := if h : (part G x).Nonempty then uniform (part G x) h else marginal G ne

theorem first_row_eq (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr) (a : Ω G) :
    rowLaw (Ordered.law ne) (look G 0) (G.vertex 0) (look G 0 a)=cellLaw G ne (G.vertex 0 a) := by
  have hn : (fiber G 0 a).Nonempty := ⟨_,apex_in_fiber G a⟩
  rw [uniform_extension_row,cellLaw,part_vertex G ne E a,dif_pos hn]

end
end ColorfulKK.Triangle
