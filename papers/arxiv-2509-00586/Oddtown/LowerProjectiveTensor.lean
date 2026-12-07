import Oddtown.LowerProjectiveParameters
import Oddtown.LowerTensor

namespace Oddtown.ProjectiveBlock
open Finset Matrix
open scoped Classical
noncomputable section

variable {ℓ : ℕ} {i : ℓ.primeFactors}

abbrev Space (i : ℓ.primeFactors) (dims : Other i→ℕ) (j : Other i) :=
  Projective.Point (FieldAt i j.1) (dims j)

def block (i : ℓ.primeFactors) (dims : Other i→ℕ) (R : Type*) [CommRing R] :
    Matrix ((j : Other i)→Space i dims j) ((j : Other i)→Space i dims j) R :=
  tensor (fun j => Projective.matrix R (FieldAt i j.1) (dims j))

private theorem factor_gram {R K : Type*} [CommRing R] [Field K] [Fintype K] {s : ℕ}
    (x y : Projective.Point K s) :
    (Projective.matrix R K s * (Projective.matrix R K s).transpose) x y =
      (((Projective.support x ∩ Projective.support y).card : ℕ) : R) := by
  rw [Matrix.mul_apply]
  symm
  calc _ = ∑ z : Projective.Point K s, if z∈Projective.support x ∩ Projective.support y
        then (1:R) else 0 := by rw [Finset.sum_boole]; congr 2; ext; simp
       _ = _ := by
          apply sum_congr rfl
          intro z _
          by_cases u : z∈Projective.support x <;> by_cases v : z∈Projective.support y <;>
            simp [Projective.matrix,u,v]

private def meet (dims : Other i→ℕ) (j : Other i) (x y : Space i dims j) : ℕ :=
  if x=y then (q i j.1)^(dims j-1) else (q i j.1-1)*(q i j.1)^(dims j-2)

private theorem block_gram (dims : Other i→ℕ) (R : Type*) [CommRing R]
    (x y : (j : Other i)→Space i dims j) :
    (block i dims R * (block i dims R).transpose) x y = ((∏ j, meet dims j (x j) (y j) : ℕ) : R) := by
  let M (j : Other i) : Matrix (Space i dims j) (Space i dims j) R := Projective.matrix R _ _
  have mul := tensor_mul M (fun j => (M j).transpose)
  change (tensor M * tensor (fun j => (M j).transpose)) x y = _
  let I := (j : Other i)→Space i dims j
  let concrete : Fintype I := inferInstance
  let classicalIndex : Fintype I := @Pi.instFintype (Other i) (Space i dims)
    (fun a b => Classical.propDecidable (a=b)) _ _
  let gram (index : Fintype I) : R :=
    letI : Fintype I := index
    ((tensor M : Matrix I I R) * (tensor (fun j => (M j).transpose) : Matrix I I R)) x y
  change gram concrete = _
  rw [show concrete=classicalIndex from Subsingleton.elim ..]
  exact (show gram classicalIndex = (tensor (fun j => M j*(M j).transpose)) x y
     from congrFun (congrFun mul.symm x) y).trans (by
    simp only [tensor,Nat.cast_prod]
    apply prod_congr rfl
    intro j _
    change (Projective.matrix R (FieldAt i j.1) (dims j) *
      (Projective.matrix R (FieldAt i j.1) (dims j)).transpose) (x j) (y j) = _
    rw [factor_gram]
    by_cases eq : x j=y j
    · simp [meet,eq,Projective.card_support,field_size j.2]
    · simp [meet,eq,Projective.card_inter_support eq,field_size j.2])

theorem block_odd (dims : Other i→ℕ) (big : ∀ j,ℓ.factorization j.1.val+2≤dims j) :
    OddRows (block i dims (ZMod ℓ)) := by
  have pos := (Nat.mem_primeFactors.mp i.2).2.2
  constructor
  · apply tensor_binary
    intro j x y
    simp [Projective.matrix]; tauto
  · intro x
    rw [block_gram]
    intro z
    letI : Fact (1<primePower i) := ⟨modulus_gt_one i⟩
    have val : component pos i ((∏ j,meet dims j (x j) (x j) : ℕ) : ZMod ℓ) = (1 : ZMod (primePower i)) := by
      rw [map_natCast,Nat.cast_prod]
      apply prod_eq_one
      intro j _
      change ((meet dims j (x j) (x j) : ℕ) : ZMod (primePower i))=1
      rw [meet,if_pos rfl,Nat.cast_pow,q_mod i j.1,one_pow]
    rw [z,map_zero] at val
    exact (zero_ne_one (α:=ZMod (primePower i))) val
  · intro x y xy
    rw [block_gram]
    apply (ZMod.equivPi ℓ pos).injective
    funext t
    change component pos t _ = component pos t 0
    rw [map_natCast,map_zero]
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    by_cases ti : t=i
    · subst t
      obtain ⟨j,diff⟩ : ∃ j,x j≠y j := by by_contra! h; exact xy (funext h)
      apply dvd_trans _ (dvd_prod_of_mem (fun j => meet dims j (x j) (y j)) (mem_univ j))
      simp only [meet,if_neg diff]
      apply dvd_mul_of_dvd_left
      apply (ZMod.natCast_eq_zero_iff ..).mp
      change ((q i j.1-1 : ℕ) : ZMod (primePower i))=0
      rw [Nat.cast_sub (q_gt_one j.2).le,Nat.cast_one,q_mod i j.1,sub_self]
    · let j : Other i := ⟨t,ti⟩
      apply dvd_trans _ (dvd_prod_of_mem (fun j => meet dims j (x j) (y j)) (mem_univ j))
      have epos := extension_pos j.2
      have dim := big j
      have div (k : ℕ) (enough : ℓ.factorization t.val≤k) : primePower t∣(q i t)^k := by
        change t.val^(ℓ.factorization t.val) ∣ (t.val^(extensionDegree i t))^k
        rw [←pow_mul]
        exact pow_dvd_pow _ (enough.trans (Nat.le_mul_of_pos_left _ epos))
      by_cases eq : x j=y j
      · simp only [meet,if_pos eq]
        exact div _ (by change ℓ.factorization t.val+2≤dims j at dim; omega)
      · simp only [meet,if_neg eq]
        exact dvd_mul_of_dvd_right (div _ (by change ℓ.factorization t.val+2≤dims j at dim; omega)) _

theorem block_component (pos : ℓ≠0) (dims : Other i→ℕ) (t : ℓ.primeFactors) :
    (block i dims (ZMod ℓ)).map (component pos t) = block i dims (ZMod (primePower t)) := by
  rw [block,tensor_map,block]
  apply congrArg tensor
  funext j x y
  by_cases h : y∈Projective.support x <;> simp [Projective.matrix,h] <;> rfl

/-- Only the selected prime-power component needs its polynomial rank
bound; each remaining tensor factor contributes at most its order. -/
theorem block_rank (dims : Other i→ℕ) (t : Other i) :
    innerRank (block i dims (ZMod (primePower t.1))) ≤
      (dims t*extensionDegree i t.1)^(blockDegree i t.1) *
        ∏ j ∈ univ.erase t, Fintype.card (Space i dims j) := by
  let M (j : Other i) := Projective.matrix (ZMod (primePower t.1)) (FieldAt i j.1) (dims j)
  have selected : innerRank (M t) ≤ (dims t*extensionDegree i t.1)^(blockDegree i t.1) := by
    let b := Module.finBasisOfFinrankEq (ZMod t.1.val) (FieldAt i t.1)
      (GaloisField.finrank t.1.val (extension_pos t.2).ne')
    exact Projective.rank_from_basis b (prime_exp_pos t.1)
  apply (innerRank_tensor M).trans
  rw [←mul_prod_erase _ (fun j => innerRank (M j)) (mem_univ t)]
  exact Nat.mul_le_mul selected (prod_le_prod' fun j _ => innerRank_width (M j))

end
end Oddtown.ProjectiveBlock
