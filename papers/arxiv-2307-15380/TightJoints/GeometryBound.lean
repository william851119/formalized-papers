import TightJoints.Varieties.Connected
import TightJoints.PackingOptimality
import TightJoints.ComponentAllocation
import TightJoints.OrderedEdges

namespace TightJoints.Varieties
open SetTheory Curves Multiplicity Multiplicity.Support Finset
open scoped Classical
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ}

/-- The dimension argument applied to the maximizing edge distributions
in Definition 6.4. Connected supports can use different handicaps. -/
theorem entropy_upper (large : 1<order m) (mp : ∀i,0<m i) :
    MultiplicityAdmissible k m true (sharpConstant (dimension k m) (order m) k m) := by
  classical
  refine ⟨(sharpConstant_pos _ _ _ _ mp).le,?_⟩
  intro K P L _ _ _ point injective V color dim live
  let s := order m
  let G (p : P) := edgesAt V color m (point p)
  let μ (p : P) := @optimal L _ (G p) (live p) s
  let ν (p : P) := value (G p) s (μ p)
  let w (p : P) := marginal (G p) (μ p)
  let ω (p : P) := jointWeight s (ν p)
  have prob (p) : μ p∈stdSimplex ℝ (G p) := (@exists_optimal L _ (G p) (live p) s).choose_spec.1
  have zp (p) : 0<ν p := Real.exp_pos _
  have weight (p) : 0<ω p := Real.rpow_pos_of_pos (zp p) _
  have counts (p) (e : G p) := ((mem_edgesAt ..).mp e.property).2
  have countBlocks (p) (e : G p) (j) : (block (G p) color e j).card=m j := by
    rw [←counts p e j]
    apply congrArg card
    ext l
    simp [block]
  have edgeJoint (p) (e : G p) := ((mem_edgesAt ..).mp e.property).1
  have factorial (p) (e : G p) : (∏ l∈e.val,(V l).dim.factorial)=∏ i,(k i).factorial^(m i) := by
    simp only [dim]
    rw [←prod_fiberwise' e.val color (fun i=>(k i).factorial)]
    simp only [prod_const,counts p e]
  have alloc (c : Component w) : Nonempty (Allocation (fun p : Member w c => w p.val)
      (fun p=>ω p.val) (fun l=>(V l).degree)
      ((∏ i,((k i).factorial:ℝ)^(m i))/((dimension k m).factorial:ℝ))) := by
    obtain ⟨b,W,hW,hb,off,cap,bal,vol⟩ := connected_degree_allocation V
      (fun p : Member w c=>point p.val) (injective.comp Subtype.val_injective)
      (fun p=>G p.val) (fun p=>μ p.val) (fun p=>prob p.val) (fun p=>edgeJoint p.val)
      (fun p=>ω p.val) (fun p=>weight p.val) (connected w c)
      (∏ i,(k i).factorial^(m i)) (fun p e _=>factorial p.val e)
    exact ⟨⟨b,hb,off,cap,W,hW,fun p=>(bal p).le,by simpa only [Nat.cast_prod,Nat.cast_pow] using vol⟩⟩
  have h := bound_from_allocations (dimension k m) s large k m mp rfl color
    (fun l : L=>(V l).degree) (fun l=>Nat.cast_pos.mpr (V l).positive) w ν zp
    (fun p=>marginal_nonneg (G p) (prob p))
    (fun p=>marginal_total (G p) s (edge_arity V color m (point p)) (prob p))
    (fun p i=>marginal_class (G p) color m (countBlocks p) i (prob p))
    (fun p=>value_product (G p) s (prob p)) alloc
  simp only [if_true]
  apply h.trans_eq
  apply congrArg (fun b:ℝ=>sharpConstant (dimension k m) s k m*b^(((s:ℝ)-1)⁻¹))
  apply prod_congr rfl
  intro i _
  apply congrArg (fun b:ℝ=>b^(m i))
  simp only [degreeSum,Nat.cast_sum,sum_filter,apply_ite Nat.cast,Nat.cast_zero]
  apply sum_congr rfl
  intro l _
  by_cases eq : color l=i <;> simp [eq]

/-- The explicit sharp constant in Theorems 1.6 and 6.6. -/
theorem theorem1_6 (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i) :
    IsLeast {C | MultiplicityAdmissible k m true C} (sharpConstant (dimension k m) (order m) k m) :=
  ⟨entropy_upper large mp,fun _ good=>Extremizer.constant_optimal large kp mp true good⟩

/-- The sharp constant for the vertex-disjoint packing multiplicity. -/
theorem theorem6_3 (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i) :
    IsLeast {C | MultiplicityAdmissible k m false C} (sharpConstant (dimension k m) (order m) k m) :=
  ⟨packing_of_entropy large (entropy_upper large mp),fun _ good=>Extremizer.constant_optimal large kp mp false good⟩

end
end TightJoints.Varieties
