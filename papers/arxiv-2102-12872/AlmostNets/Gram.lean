import AlmostNets.Character
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace AlmostNets
open Finset Matrix
open scoped Classical
noncomputable section
variable {q d : ℕ}

def prefixBox (hq : 0<q) (j : Fin d) (l : ℕ) : BasicBox q d where
  depth i := if i=j then l else 0
  address _ := ⟨0,pow_pos hq _⟩

theorem prefixBox_level (hq : 0<q) (j : Fin d) (l : ℕ) : (prefixBox hq j l).level=l := by
  simp [prefixBox,BasicBox.level]

def Row (d k : ℕ) := ↥((Finset.univ : Finset (Fin d)).powersetCard k)
instance (d k : ℕ) : Fintype (Row d k) := inferInstanceAs (Fintype (↥(_ : Finset _)))
instance (d k : ℕ) : DecidableEq (Row d k) := Classical.decEq _
theorem row_card (d k : ℕ) : Fintype.card (Row d k)=d.choose k := by simp [Row]

theorem padded_sets {k : ℕ} (J K : Row d k) (hd : 2*k≤d) :
    ∃ I : Finset (Fin d), J.val⊆I ∧ K.val⊆I ∧ I.card=2*k := by
  have j := (Finset.mem_powersetCard.mp J.property).2
  have k' := (Finset.mem_powersetCard.mp K.property).2
  obtain ⟨I,hu,_,card⟩ := Finset.exists_subsuperset_card_eq (n:=2*k) (Finset.subset_univ (J.val∪K.val))
    ((Finset.card_union_le J.val K.val).trans (by omega)) (by simpa using hd)
  exact ⟨I,Finset.subset_union_left.trans hu,Finset.subset_union_right.trans hu,card⟩

theorem box_count_bounds {n : ℕ} {m ε : ℝ} {P : Finset (Point d)} (net : IsAlmostNet q n m ε P)
    (hq : 0<q) (B : BasicBox q d) (I : Finset (Fin d)) (hn : B.level+I.card=n) :
    (q:ℝ)^I.card*((1-ε)*m) ≤ B.count P ∧ (B.count P:ℝ) ≤ (q:ℝ)^I.card*((1+ε)*m) := by
  have h (a : I→Fin q) := net.boxes (B.split I a) ((B.split_level I a).trans hn)
  rw [B.count_eq_sum I hq P net.unitCube,Nat.cast_sum]
  constructor
  · simpa [Fintype.card_pi] using (Finset.sum_le_sum (s:=univ) (fun a _ ↦ (h a).1))
  · simpa [Fintype.card_pi] using (Finset.sum_le_sum (s:=univ) (fun a _ ↦ (h a).2))

def BasicBox.sample (B : BasicBox q d) (P : Finset (Point d)) := P.filter (· ∈ B.carrier)

def characterMatrix [NeZero q] (k : ℕ) (B : BasicBox q d) (P : Finset (Point d)) :
    Matrix (Row d k) (B.sample P) ℂ :=
  Matrix.of fun J v ↦ ZMod.stdAddChar (weight J.val
    (fun j ↦ ZMod.finEquiv q (B.digit (NeZero.pos q) v.val j)))

def gram [NeZero q] (k : ℕ) (B : BasicBox q d) (P : Finset (Point d)) :
    Matrix (Row d k) (Row d k) ℂ :=
  ((B.count P : ℂ)⁻¹ • characterMatrix k B P) * (characterMatrix k B P)ᴴ

theorem gram_hermitian [NeZero q] (k : ℕ) (B : BasicBox q d) (P : Finset (Point d)) :
    (gram k B P).IsHermitian := by
  unfold gram Matrix.IsHermitian
  simp [Matrix.smul_mul,Matrix.conjTranspose_smul]

private theorem gram_entry [NeZero q] (k : ℕ) (B : BasicBox q d) (P : Finset (Point d))
    (J K : Row d k) :
    gram k B P J K = (B.count P : ℂ)⁻¹ * ∑ x ∈ B.sample P, ZMod.stdAddChar
      (weight J.val (fun j ↦ ZMod.finEquiv q (B.digit (NeZero.pos q) x j)) -
       weight K.val (fun j ↦ ZMod.finEquiv q (B.digit (NeZero.pos q) x j))) := by
  have twist (u v : ZMod q) : ZMod.stdAddChar u * star (ZMod.stdAddChar v) = ZMod.stdAddChar (u-v) := by
    rw [AddChar.map_sub_eq_div,div_eq_mul_inv]
    exact congrArg _ ((Circle.coe_inv_eq_conj (ZMod.toCircle v)).symm.trans (Circle.coe_inv _))
  unfold gram
  rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  congr 1
  simp only [characterMatrix,Matrix.of_apply,Matrix.conjTranspose_apply,twist]
  exact Finset.sum_coe_sort (B.sample P) (fun x : Point d ↦ ZMod.stdAddChar
    (weight J.val (fun j ↦ ZMod.finEquiv q (B.digit (NeZero.pos q) x j)) -
     weight K.val (fun j ↦ ZMod.finEquiv q (B.digit (NeZero.pos q) x j))))

theorem claim_six [NeZero q] {k n : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (hm : 0<m) (he : 0≤ε) (small : ε≤1/2)
    (hd : 2*k≤d) (B : BasicBox q d) (hn : B.level+2*k=n) :
    (∀ J, gram k B P J J=1) ∧ (∀ J K, J≠K → ‖gram k B P J K‖≤2*ε) := by
  have size (J K : Row d k) := padded_sets J K hd
  have low (J K : Row d k) : (q:ℝ)^(2*k)*((1-ε)*m) ≤ B.count P := by
    obtain ⟨I,_,_,hi⟩ := size J K
    simpa only [hi] using (box_count_bounds net (by omega) B I (by rwa [hi])).1
  have eqpos : 0<1-ε := by linarith
  have pos (J : Row d k) : 0<(B.count P : ℝ) := (by positivity : 0<(q:ℝ)^(2*k)*((1-ε)*m)).trans_le (low J J)
  constructor
  · intro J
    rw [gram_entry]
    simp only [sub_self,AddChar.map_zero_eq_one,Finset.sum_const,nsmul_eq_mul,mul_one]
    have nn : (B.count P : ℂ)≠0 := by exact_mod_cast (Nat.cast_pos.mp (pos J)).ne'
    exact inv_mul_cancel₀ nn
  · intro J K ne
    have nj : ¬ J.val⊆K.val := by
      intro h
      have cj := (Finset.mem_powersetCard.mp J.property).2
      have ck := (Finset.mem_powersetCard.mp K.property).2
      exact ne (Subtype.ext (Finset.eq_of_subset_of_card_le h (by omega)))
    obtain ⟨j,hj,hk⟩ := Finset.not_subset.mp nj
    obtain ⟨I,hJ,hK,hi⟩ := size J K
    have corr := digit_correlation net hq B I J.val K.val hJ hK (by rwa [hi]) j hj hk
    rw [hi] at corr
    rw [gram_entry,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
    apply (div_le_iff₀ (pos J)).mpr
    apply corr.trans
    have h := low J K
    have a := mul_le_mul_of_nonneg_left h (show 0≤2*ε by positivity)
    have half : 1≤2*(1-ε) := by linarith
    have h' := mul_le_mul_of_nonneg_right half (show 0≤(q:ℝ)^(2*k)*(ε*m) by positivity)
    nlinarith only [a,h']

end
end AlmostNets
