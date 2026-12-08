import ColorfulKK.WedgeEvents
import ColorfulKK.EntropyInput

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] {r : ℕ}

/-- A vertex from a supported class identifies that class. -/
def readClass (A : I → Law V) (x : V) : I :=
  if h : ∃ i, x ∈ support (A i) then h.choose else Classical.choice ‹Nonempty I›

theorem readClass_of_mem (A : I → Law V) (disj : Pairwise (fun i j => Disjoint (support (A i)) (support (A j))))
    {i : I} {v : V} (hit : v ∈ support (A i)) : readClass A v = i := by
  have h : ∃ j, v ∈ support (A j) := ⟨i,hit⟩
  rw [readClass,dif_pos h]
  by_contra ne
  exact disjoint_left.mp (disj ne) h.choose_spec hit

private theorem push_constant_on_support {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Law X) (f : X → Y) (y : Y) (h : ∀ x, 0 < P.mass x → f x=y) :
    push P f = push P (fun _=>y) := by
  apply Law.ext_mass
  intro b
  rw [push_mass,push_mass]
  apply sum_congr rfl
  intro x _
  rcases (P.nonneg x).eq_or_lt with hz|pos
  · simp [←hz]
  · simp [h x pos]

theorem read_single (A : I → Law V) (disj : Pairwise (fun i j => Disjoint (support (A i)) (support (A j)))) :
    push (modelSingle A) (readClass A) = indexLaw I := by
  rw [modelSingle,push_mixture]
  apply Law.ext_mass
  intro b
  have pt (i : I) : push (A i) (readClass A) = push (A i) (fun _=>i) :=
    push_constant_on_support _ _ _ (fun x hx => readClass_of_mem A disj ((mem_support ..).mpr hx))
  simp only [mixture_mass,pt,push_mass]
  simp [Law.total]

def indexTag (H : Graph I r) (z : I×I) := (z.1,H.color z.1 z.2)
def readTag (A : I → Law V) (z : (V×V)×Option (Fin r)) := (readClass A z.1.1,z.2)

theorem read_modelColor (H : Graph I r) (A : I → Law V)
    (disj : Pairwise (fun i j => Disjoint (support (A i)) (support (A j)))) :
    push (modelColor H A) (readTag A) = push (edgeIndices (I:=I)) (indexTag H) := by
  rw [modelColor,push_mixture]
  have pt (ij : I×I) : push (push (iid2 (A ij.1) (A ij.2))
        (fun z=>(z,H.color ij.1 ij.2))) (readTag A) =
      push (iid2 (A ij.1) (A ij.2)) (fun _=>indexTag H ij) := by
    rw [push_comp]
    apply push_constant_on_support
    intro x hx
    have pos := push_mass_pos_of (iid2 (A ij.1) (A ij.2)) Prod.fst hx
    rw [iid2,joint_fst] at pos
    exact Prod.ext (readClass_of_mem A disj ((mem_support ..).mpr pos)) rfl
  apply Law.ext_mass
  intro b
  simp only [mixture_mass,pt,push_mass]
  apply sum_congr rfl
  intro ij _
  by_cases hit : indexTag H ij=b <;> simp [hit,Law.total]

def colorSet (r : ℕ) := univ.image (some : Fin r → Option (Fin r))

def uniformColor (r : ℕ) (hr : 3 ≤ r) := uniform (colorSet r)
  (show (colorSet r).Nonempty from ⟨some ⟨0,by omega⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩)

theorem colorSet_card (r : ℕ) : (colorSet r).card = r := by
  simp [colorSet,card_image_of_injective _ (Option.some_injective _)]

theorem color_uniform_close [DecidableEq V] (G : Graph V r) (P : Law (G.Sample 3))
    (hr : 3 ≤ r) (sym : G.Symmetric P) :
    tv (push P (fun a => (G.vertex 0 a,G.edgeColor 0 1 a)))
      (joint (push P (G.vertex 0)) (fun _ => uniformColor r hr)) ≤
      sqrt ((4*((r:ℝ)-1)*Triangle.slack G P)/2) := by
  let S (_ : V) := colorSet r
  let R := push P (fun a => (G.vertex 0 a,G.edgeColor 0 1 a))
  let L := push P (G.vertex 0)
  have ne (x : V) : (S x).Nonempty := by
    exact ⟨some ⟨0,by omega⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  apply corollary6_11 R L S ne _ _ (n:=r) (fun _ _ => colorSet_card r)
  · exact (sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (Triangle.lemma6_5fg G P hr sym).1))
  · unfold R L
    rw [push_comp]; rfl
  · intro z hz
    obtain ⟨a,rfl,_⟩ := (push_mass_pos_iff ..).mp hz
    have e := G.colored a (by decide : (0:Fin 3) ≠ 1)
    cases h : G.edgeColor 0 1 a with
    | none => change (G.edgeColor 0 1 a).isSome = true at e; simp [h] at e
    | some c => exact mem_image.mpr ⟨c,mem_univ _,rfl⟩

theorem tag_model_close [DecidableEq V] (G : Graph V r) (P : Law (G.Sample 3))
    (hr : 3 ≤ r) (sym : G.Symmetric P) (H : Graph I r) (A : I → Law V)
    (disj : Pairwise (fun i j => Disjoint (support (A i)) (support (A j))))
    {D : ℝ} (tag : tv (push P (Triangle.colorView G)) (modelColor H A) ≤ D)
    (single : tv (push P (G.vertex 0)) (modelSingle A) ≤ D) :
    tv (push (edgeIndices (I:=I)) (indexTag H)) (joint (indexLaw I) (fun _=>uniformColor r hr))
      ≤ 2*D + sqrt ((4*((r:ℝ)-1)*Triangle.slack G P)/2) := by
  let f := fun z : V × Option (Fin r) => (readClass A z.1,z.2)
  let T := push P (fun a => (G.vertex 0 a,G.edgeColor 0 1 a))
  let C := uniformColor r hr
  let L := push P (G.vertex 0)
  have law : push (push P (Triangle.colorView G)) (readTag A) = push T f := by
    unfold T; rw [push_comp,push_comp]; rfl
  have left := tv_push (modelColor H A) (push P (Triangle.colorView G)) (readTag A)
  rw [read_modelColor H A disj,law,tv_symm (modelColor H A)] at left
  have mid := tv_push T (joint L (fun _=>C)) f
  have uniform_eq : push (joint L (fun _=>C)) f = joint (push L (readClass A)) (fun _=>C) :=
    joint_observe L (readClass A) (fun _=>C)
  rw [uniform_eq] at mid
  have right := tv_push L (modelSingle A) (readClass A)
  rw [read_single A disj] at right
  have total := tv_triangle (push (edgeIndices (I:=I)) (indexTag H)) (push T f)
    (joint (indexLaw I) (fun _=>C))
  have inner := tv_triangle (push T f) (joint (push L (readClass A)) (fun _=>C))
    (joint (indexLaw I) (fun _=>C))
  rw [tv_common_kernel] at inner
  linarith [left.trans tag,mid.trans (color_uniform_close G P hr sym),right.trans single]

end
end ColorfulKK.Stability
