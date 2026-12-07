import ConvexHoles.EllipticBasis
import ConvexHoles.ArtinSchreier
import ConvexHoles.JetPatch

namespace ConvexHoles
open PowerSeries Submodule Finset
open scoped Classical
noncomputable section

/-- The four finite rational points of the elliptic curve y²+y=x³+x. -/
def ellipticPoints : Fin 4 ≃ BitField × BitField :=
  Fintype.equivOfCardEq (by decide)

def ellipticX (i : Fin 4) : FormalBits := PowerSeries.X + PowerSeries.C (ellipticPoints i).1
def ellipticY (i : Fin 4) : FormalBits :=
  artinSchreierRoot ((ellipticX i)^3+ellipticX i) + PowerSeries.C (ellipticPoints i).2

@[simp] theorem ellipticX_zero (i : Fin 4) : constantCoeff (ellipticX i)=(ellipticPoints i).1 := by simp [ellipticX]
@[simp] theorem ellipticY_zero (i : Fin 4) : constantCoeff (ellipticY i)=(ellipticPoints i).2 := by simp [ellipticY]

theorem elliptic_relation (i : Fin 4) : ellipticY i^2+ellipticY i=ellipticX i^3+ellipticX i := by
  letI : CharP FormalBits 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R:=BitField)) 2
  have van (a : BitField) : a^3+a=0 := by fin_cases a <;> decide
  have byz (b : BitField) : b^2+b=0 := by fin_cases b <;> decide
  have eq := artinSchreierRoot_equation ((ellipticX i)^3+ellipticX i) (by simp [van])
  unfold ellipticY
  rw [add_pow_char, ←map_pow, add_add_add_comm, eq, ←map_add, byz, map_zero, add_zero]

/-- The pole-ordered basis starts at weights 0,2,3,4,… . -/
def ellipticRows (j : ℕ) (i : Fin 4) : FormalBits :=
  ellipticBasis (ellipticX i) (ellipticY i) (if j=0 then 0 else j+1)

private theorem map_basis {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x y : A) (n : ℕ) :
    f (ellipticBasis x y n)=ellipticBasis (f x) (f y) n := by
  unfold ellipticBasis; split_ifs <;> simp

theorem elliptic_jet_spans (m : ℕ) (k : Fin 4 → ℕ) (hm : 1<m) (size : (∑ i, k i)=m-1) :
    span BitField ((fun j i => jet (k i) (ellipticRows j i)) '' Set.Iio m) = ⊤ := by
  let x : JetProduct k := fun i => jet (k i) (ellipticX i)
  let y : JetProduct k := fun i => jet (k i) (ellipticY i)
  have rel : y^2+y=x^3+x := by
    funext i
    simpa [x,y] using congrArg (jet (k i)) (elliptic_relation i)
  let S := ellipticSpan (K:=BitField) x y rel
  have mx : x∈S := by simpa [ellipticBasis] using elliptic_mem_span (K:=BitField) x y rel 2
  have my : y∈S := by simpa [ellipticBasis] using elliptic_mem_span (K:=BitField) x y rel 3
  have full : S=⊤ := by
    apply jet_patch
    · intro i
      let a := (ellipticPoints i).1
      let b := (ellipticPoints i).2
      let f := fun j => (1+(ellipticX j-PowerSeries.C a))*(1+(ellipticY j-PowerSeries.C b))
      refine ⟨f,?_,?_⟩
      · have h := S.mul_mem (S.add_mem S.one_mem (S.sub_mem mx (S.algebraMap_mem a)))
              (S.add_mem S.one_mem (S.sub_mem my (S.algebraMap_mem b)))
        convert h using 1
        funext j
        change jet (k j) ((1+(ellipticX j-C a))*(1+(ellipticY j-C b))) =
          (1+(jet (k j) (ellipticX j)-jet (k j) (C a)))*
            (1+(jet (k j) (ellipticY j)-jet (k j) (C b)))
        simp
      · intro j
        have key (a c : BitField) : 1+(c-a)=if c=a then 1 else 0 := by fin_cases a <;> fin_cases c <;> decide
        simp only [f,map_mul,map_add,map_sub,map_one,ellipticX_zero,ellipticY_zero,constantCoeff_C,key]
        by_cases e : j=i
        · subst j; simp [a,b]
        · have ne : ¬ ((ellipticPoints j).1=a ∧ (ellipticPoints j).2=b) :=
            fun h => e (ellipticPoints.injective (Prod.ext h.1 h.2))
          split_ifs <;> simp_all
    · intro i
      refine ⟨x - algebraMap BitField _ (ellipticPoints i).1,S.sub_mem mx (S.algebraMap_mem _),?_⟩
      change jet (k i) (ellipticX i) - jet (k i) (PowerSeries.C _) = _
      simp [ellipticX]
  have spans := elliptic_interpolates (K:=BitField) x y rel full
  have rank := jetProduct_finrank k
  rw [rank,size,show m-1+2=m+1 by omega] at spans
  rw [←spans]
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨j,hj,rfl⟩
    change j<m at hj
    let n := if j=0 then 0 else j+1
    have bv : (fun i => jet (k i) (ellipticRows j i)) = ellipticBasis x y n := by
      funext i
      change jet (k i) (ellipticBasis (ellipticX i) (ellipticY i) n) = _
      unfold ellipticBasis
      split_ifs <;> simp [x,y]
    change (fun i => jet (k i) (ellipticRows j i)) ∈ _
    rw [bv]
    exact subset_span ⟨n,by dsimp [n]; split <;> change _ < m+1 <;> omega,rfl⟩
  · rintro _ ⟨n,hn,rfl⟩
    by_cases gap : n=1
    · subst n; simp
    · let j := n-1
      have eq : (if j=0 then 0 else j+1)=n := by dsimp [j]; split <;> omega
      apply subset_span
      refine ⟨j,show j<m by dsimp [j]; change n<m+1 at hn; omega,?_⟩
      funext i
      change jet (k i) (ellipticBasis (ellipticX i) (ellipticY i) (if j=0 then 0 else j+1))=_
      rw [eq]
      unfold ellipticBasis
      split_ifs <;> simp [x,y]

end
end ConvexHoles
