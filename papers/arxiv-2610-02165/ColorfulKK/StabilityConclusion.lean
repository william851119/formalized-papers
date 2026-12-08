import ColorfulKK.DegreeTransfer
import ColorfulKK.StabilityConstants
import ColorfulKK.TriangleTransfer

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (G.Sample 3))

/-- The four conclusions of Theorem 6.19, with explicit absolute constants.
The index of the three independent draws is uniform on ordered rainbow triangles. -/
def AffineApproximation (ε : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (H : Graph I r) (A : I → Law V),
    Fintype.card I = (r-1)^2 ∧
    Pairwise (fun i j => Disjoint (support (A i)) (support (A j))) ∧
    (∀ i j, i ≠ j → ∃ c : Fin r, H.color i j = some c ∧
      wrongColor G H A i j ≤ 10^6*(r:ℝ)^6*sqrt ε) ∧
    H.PlaneColoring ∧
    let S := univ.filter (fun z : (I×I)×I => H.Rainbow z.1.1 z.1.2 z.2)
    ∃ h : S.Nonempty, tv (triangleLaw G P)
      (mixture (uniform S h) (fun z => iid3 (A z.1.1) (A z.1.2) (A z.2))) ≤
        7*10^6*(r:ℝ)^2*sqrt ε

theorem affineApproximation_mono {a b : ℝ} (h : AffineApproximation G P a) (le : a≤b) :
    AffineApproximation G P b := by
  obtain ⟨I,f,H,A,size,disj,edge,plane,non,dist⟩ := h
  refine ⟨I,f,H,A,size,disj,?_,plane,non,?_⟩
  · intro i j ij
    obtain ⟨c,hc,cap⟩ := edge i j ij
    exact ⟨c,hc,cap.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt le) (by positivity))⟩
  · exact dist.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt le) (by positivity))

theorem affineApproximation_of_models {I : Type} [Fintype I] [Nonempty I] (H : Graph I r)
    (A : I → Law V) (sym : G.Symmetric P) (s : Scale r (Triangle.slack G P))
    (size : Fintype.card I = (r-1)^2) (complete : H.Complete)
    (disj : Pairwise (fun i j => Disjoint (support (A i)) (support (A j))))
    {D : ℝ} (hD : D ≤ 10^6*(r:ℝ)^2*sqrt (Triangle.slack G P))
    (errors : ∀ i j, i ≠ j → wrongColor G H A i j ≤ (Fintype.card I*(Fintype.card I-1):ℕ)*D)
    (tag : tv (push P (Triangle.colorView G)) (modelColor H A) ≤ D)
    (single : tv (push P (G.vertex 0)) (modelSingle A) ≤ D)
    (all : tv (push (Triangle.tailMix G P) (Triangle.tripleView G)) (modelTriple H A false) ≤ D)
    (same : tv (push (Triangle.extension G P 1) (Triangle.tripleView G)) (modelTriple H A true) ≤ D) :
    AffineApproximation G P (Triangle.slack G P) := by
  have hr := s.colors
  obtain ⟨tagSmall,wedgeSmall,pairBound,triangleBound⟩ := scaled_bounds s ((tv_nonneg ..).trans single) hD
  have den : (pairCount r:ℝ) = (Fintype.card I:ℝ)*(r*(r-2):ℕ) := by
    rw [size]; simp [pairCount,Nat.cast_mul]
  rw [den] at tagSmall
  have degree := lemma6_33 G P H A hr sym size disj tag single tagSmall
  have gap : Triangle.slack G P ≤ 1/64 := by linarith [s.error_le_root,s.root_small]
  have close := Triangle.lemma6_34 G P H A hr sym gap size complete degree all same
  rw [order_pairCount hr size] at errors
  have wedge := lemma6_35 H G P A hr size complete degree close errors wedgeSmall
  have plane := plane_of_rainbow_extensions H hr size complete degree
    (fun i j k ij ik _ diff => wedge i j k ⟨ij,ik,diff⟩)
  obtain ⟨non,uniformLaw⟩ := uniform_rainbow_indices H hr size complete degree wedge
  refine ⟨I,inferInstance,H,A,size,disj,?_,plane,non,?_⟩
  · intro i j ij
    cases col : H.color i j with
    | none => simpa [col] using complete ij
    | some c => exact ⟨c,rfl,(errors i j ij).trans pairBound⟩
  · unfold differentTriple at close
    rw [uniformLaw] at close
    exact close.trans triangleBound

end
end ColorfulKK.Stability
