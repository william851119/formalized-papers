import ColorfulKK.TriangleCompanion

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] {r : ℕ}

/-- An empty class receives an arbitrary row; its selector has probability zero. -/
def uniformOr (S : Finset I) := if h : S.Nonempty then uniform S h else uniform univ univ_nonempty

theorem uniformOr_hit (S : Finset I) (h : S.Nonempty) : uniformOr S=uniform S h := dif_pos h

def indexLaw (I : Type*) [Fintype I] [Nonempty I] : Law I := uniform univ univ_nonempty
def other (i : I) := uniformOr (univ.erase i)
def edgeIndices : Law (I×I) := joint (indexLaw I) other

def iid2 (P Q : Law V) := joint P (fun _=>Q)
def iid3 (P Q R : Law V) := joint (iid2 P Q) (fun _=>R)

def modelSingle (A : I→Law V) := mixture (indexLaw I) A
def modelDiagonal (A : I→Law V) := mixture (indexLaw I) (fun i=>iid2 (A i) (A i))
def modelPair (A : I→Law V) := mixture (edgeIndices (I:=I)) (fun ij=>iid2 (A ij.1) (A ij.2))

def modelColor (H : Graph I r) (A : I→Law V) := mixture (edgeIndices (I:=I))
  (fun ij=>push (iid2 (A ij.1) (A ij.2)) (fun z=>(z,H.color ij.1 ij.2)))

def allowedThird (H : Graph I r) (same : Bool) (i j : I) : Finset I :=
  (univ.erase i).filter (fun k=>same=false ∨ H.color i k=H.color i j)

def tripleIndices (H : Graph I r) (same : Bool) := joint (edgeIndices (I:=I))
  (fun ij=>uniformOr (allowedThird H same ij.1 ij.2))

def modelTriple (H : Graph I r) (A : I→Law V) (same : Bool) := mixture (tripleIndices H same)
  (fun ijk=>iid3 (A ijk.1.1) (A ijk.1.2) (A ijk.2))

def wrongColor (G : Graph V r) (H : Graph I r) (A : I→Law V) (i j : I) :=
  eventMass (iid2 (A i) (A j)) (univ.filter (fun z=>G.color z.1 z.2≠H.color i j))

def averageWrong (G : Graph V r) (H : Graph I r) (A : I→Law V) :=
  ∑ij,(edgeIndices (I:=I)).mass ij*wrongColor G H A ij.1 ij.2

end
end ColorfulKK.Stability

namespace ColorfulKK.Triangle
variable {V : Type*} [Fintype V] {r : ℕ} (G : Graph V r)
noncomputable def tripleView (z : Ω G×V) := (G.pair 0 1 z.1,z.2)
noncomputable def colorView (a : Ω G) := (G.pair 0 1 a,G.edgeColor 0 1 a)
end ColorfulKK.Triangle
