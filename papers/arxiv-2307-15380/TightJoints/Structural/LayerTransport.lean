import TightJoints.Structural.TransverseRoots

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ}

/-- A single homogeneous, top-axis slice of f, calculated in the two sets
of joint coordinates. The second chart uses the shared line as its j-axis. -/
structure TransportedLayer (C : Configuration K P L d) (p q : P) (i j : Fin d)
    (f : Poly (Fin d) K) (a : Exponent d) where
  changeBasis : Poly (Fin d) K ≃ₐ[K] Poly (Fin d) K
  localPart : Poly (Fin d) K
  remotePart : Poly (Fin d) K
  local_nonzero : localPart≠0
  compatible : changeBasis remotePart=localPart
  local_support : ∀b∈localPart.support,∃u : Exponent d,
    u.degree=a.degree ∧ u i=a i ∧ C.jet p u f≠0 ∧ b=u.erase i
  remote_support : ∀b∈remotePart.support,b j=0 ∧ b.degree=(a.erase i).degree ∧
    transverseRestriction (C:=C) q j b f≠0
  coordinate : ∀k,k≠j → ∀x,eval ((C.chart p).symm x) (changeBasis (X k))=(C.chart q).symm x k

end
end TightJoints.Structural
