import TightJoints.Structural.TopLayer
import TightJoints.Structural.RemoteCoordinates
import TightJoints.Structural.LayerTransport
import TightJoints.Structural.LinearFactors
import TightJoints.Structural.Hyperplanes

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

private theorem degree_product (T : Finset (Fin d)) (k : ℕ) :
    ((∏i∈T,(X i : Poly (Fin d) K))^k).totalDegree=T.card*k := by
  rw [←prod_pow]
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,totalDegree_mul_of_isDomain
      (pow_ne_zero _ (X_ne_zero _)) (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)),
      totalDegree_X_pow,ih,Nat.succ_mul,Nat.add_comm]

/-- Final factor argument in Lemma 4.2. The root multiplicities and the
two expansions imply equality of the two families of transverse hyperplanes. -/
theorem sharing_from_layer {M : ℝ} {pr : Precision d M} (tight : Tight C M) (hd : 0<d)
    (nontrivial : (d:ℝ)<M) {n : ℕ} {f : Poly (Fin d) K} {p q : P} {i j : Fin d}
    {a : Exponent d} (top : TopLayer C M pr n p i f a)
    (D : TransportedLayer C p q i j f a) : linePlanes C p i=linePlanes C q j := by
  let T := (univ : Finset (Fin d)).erase i
  let k := ⌈(1/M-pr.remoteError)*n⌉₊
  let r := (a.erase i).degree
  have ord {b : Exponent d} (hb : b∈D.localPart.support) : b.degree=r := by
    obtain ⟨u,du,ui,_,rfl⟩ := D.local_support b hb
    simp only [r,erase_degree,du,ui]
  have divis : (∏i∈T,(X i : Poly (Fin d) K))^k∣D.localPart := by
    apply transverse_product_dvd
    intro b hb l hl
    obtain ⟨u,du,ui,nu,rfl⟩ := D.local_support b hb
    have lne := (mem_erase.mp hl).1
    rw [Finsupp.erase_ne lne]
    apply Nat.ceil_le.mpr
    have lower := (abs_le.mp (top.coordinates tight hd nontrivial du nu l)).1
    have room := mul_le_mul_of_nonneg_right pr.covers (Nat.cast_nonneg n)
    simp only [div_eq_mul_inv,one_mul] at lower ⊢
    linarith
  obtain ⟨h,eq⟩ := divis
  have nz : h≠0 := fun zero => D.local_nonzero (by rwa [zero,mul_zero] at eq)
  have degree : D.localPart.totalDegree≤r := Finset.sup_le (fun b hb => (ord hb).le)
  rw [eq,totalDegree_mul_of_isDomain (pow_ne_zero _ (prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)) nz,
    degree_product] at degree
  have tc : T.card=d-1 := by simp [T]
  rw [tc] at degree
  have coef : (((d-1:ℕ):ℝ)*k+h.totalDegree)≤r := by exact_mod_cast degree
  rw [Nat.cast_sub hd,Nat.cast_one] at coef
  have size := top.transverse_size tight hd nontrivial
  have base : (1/M-pr.remoteError)*n≤k := Nat.le_ceil _
  have fact := mul_le_mul_of_nonneg_left base (by exact sub_nonneg.mpr (by exact_mod_cast hd : (1:ℝ)≤d))
  have gap := mul_lt_mul_of_pos_right pr.slack (Nat.cast_pos.mpr top.positive)
  have small : h.totalDegree<k := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    change _≤(r:ℝ) ∧ (r:ℝ)≤_ at size
    nlinarith only [coef,size.2,base,fact,gap]
  apply (eq_of_subset_of_card_le ?_ (by simp)).symm
  intro H hH
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hH
  have lj := (mem_erase.mp hl).1
  have remote : (X l : Poly (Fin d) K)^k∣D.remotePart := by
    suffices div : (∏u∈({l}: Finset (Fin d)),(X u : Poly (Fin d) K))^k∣D.remotePart by simpa using div
    apply transverse_product_dvd
    intro b hb u hu
    have equal : u=l := mem_singleton.mp hu
    subst u
    obtain ⟨zero,db,live⟩ := D.remote_support b hb
    apply Nat.ceil_le.mpr
    exact pr.remote_lower tight hd nontrivial top.degree top.jets q j l lj b zero live
      (db ▸ size.1) (db ▸ size.2)
  have dv : (D.changeBasis (X l))^k∣D.localPart := by
    simpa only [map_pow,D.compatible] using map_dvd D.changeBasis remote
  rw [eq] at dv
  obtain ⟨v,hv,c,cnz,poly⟩ := matching_linear_factor T (transported_variable_prime D.changeBasis l) nz small dv
  refine mem_image.mpr ⟨v,hv,?_⟩
  ext x
  have val := congrArg (eval ((C.chart p).symm x)) poly
  simp only [eval_X,map_mul,eval_C,D.coordinate l lj x] at val
  change (C.chart p).symm x v=0 ↔ (C.chart q).symm x l=0
  rw [val,mul_eq_zero]
  simp [cnz]

end
end TightJoints.Structural
