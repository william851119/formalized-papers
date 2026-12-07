import ConvexHoles.ExactSequences
import AlmostNets.ShiftedCells
import Mathlib.Data.Nat.ModEq

namespace ConvexHoles
open Polynomial Finset AlmostNets
open scoped Classical
noncomputable section

variable {s : ℕ} {e : Fin s → ℕ} (p : ∀ i, Radix 2 (e i))
abbrev DigitAddresses (k : Fin s → ℕ) := ∀ i, Fin ((2^(e i))^(k i))

private def digits (k : Fin s → ℕ) (f : Poly 2) : DigitAddresses (e:=e) k :=
  fun i => ⟨(p i).blockPrefix _ f,(p i).prefix_lt _ _⟩

private def wholeLength (k : Fin s → ℕ) := ∑ i, e i*k i

/-- The full radix blocks and the unused high coefficients parametrize the
entire degree-limited polynomial space, allowing unequal place degrees. -/
def radixCRT (co : Pairwise fun i j => IsCoprime (p i).polynomial (p j).polynomial)
    (k : Fin s → ℕ) {m : ℕ} (hm : wholeLength (e:=e) k≤m) (h : Poly 2) :
    ↥(boundedPolys 2 m) ≃ DigitAddresses (e:=e) k × (Fin (m-wholeLength (e:=e) k) → ZMod 2) := by
  let len := wholeLength (e:=e) k
  let D := ∏ i, (p i).polynomial^(k i)
  have nz : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (p i).nonzero)
  have degree : D.natDegree=len := by
    rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (p i).nonzero)]
    simp only [natDegree_pow, Radix.degree_eq, Nat.mul_comm, len, wholeLength]
  apply Equiv.ofBijective (fun f : ↥(boundedPolys 2 m) =>
    (digits p k (h+f), (fun j : Fin (m-len) => (f:Poly 2).coeff (len+j))))
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro f g same
    have d : D ∣ (f:Poly 2)-g := by
      apply Fintype.prod_dvd_of_coprime (fun i j ne => (co ne).pow)
      intro i
      have eq := congrArg Fin.val (congrFun (congrArg Prod.fst same) i)
      simpa only [add_sub_add_left_eq_sub] using ((p i).blockPrefix_eq_iff _ _ _).mp eq
    apply Subtype.ext
    by_contra ne
    have ord := degree_le_of_dvd d (sub_ne_zero.mpr ne)
    rw [degree_eq_natDegree nz,degree] at ord
    apply (not_lt_of_ge ord)
    rw [degree_lt_iff_coeff_zero]
    intro j lj
    rw [coeff_sub, sub_eq_zero]
    by_cases jm : j<m
    · have e' := congrFun (congrArg Prod.snd same) (⟨j-len,by omega⟩ : Fin (m-len))
      simpa only [Nat.add_sub_of_le lj] using e'
    · have z (f : ↥(boundedPolys 2 m)) : (f:Poly 2).coeff j=0 :=
        (degree_lt_iff_coeff_zero _ _).mp (mem_boundedPolys.mp f.property) _ (by omega)
      rw [z f,z g]
  · simp only [Fintype.card_coe,boundedPolys_card,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,DigitAddresses,Fintype.card_pi,←pow_mul,Finset.prod_pow_eq_pow_sum]
    rw [←pow_add]
    congr 1
    change m = wholeLength (e:=e) k + (m-wholeLength (e:=e) k)
    omega

private def extra (a l : ℕ) := (a - l%a)%a
private def blocks (a l : ℕ) := (l + extra a l)/a

private theorem blocks_exact {a : ℕ} (ha : 0<a) (l : ℕ) :
    a*blocks a l = l+extra a l := by
  have rem := Nat.mod_lt l ha
  by_cases z : l%a=0
  · simp [extra,blocks,z,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero z)]
  · have pn : a-l%a<a := by omega
    have hd : l+(a-l%a)=a*(l/a+1) := by
      have := Nat.mod_add_div l a
      rw [Nat.mul_add,Nat.mul_one]
      omega
    simp only [extra,blocks,Nat.mod_eq_of_lt pn,hd,Nat.mul_div_cancel_left _ ha]

private def digitSplit (a l : ℕ) (ha : 0<a) :
    Fin ((2^a)^(blocks a l)) ≃ BinaryWord l × BinaryWord (extra a l) :=
  (finCongr (by rw [←pow_mul, blocks_exact ha, pow_add])).trans finProdFinEquiv.symm

private theorem split_cell {a : ℕ} (r : Radix 2 a) (z : Prefix) (f : Poly 2) :
    z.Contains (r.coordinate f) ↔
      (digitSplit a z.len r.positive ⟨r.blockPrefix (blocks a z.len) f,r.prefix_lt _ _⟩).1 = z.addr := by
  let v := r.blockPrefix (blocks a z.len) f
  let l := z.len
  let b := extra a l
  change _ ↔ (⟨v/2^b, _⟩ : Fin (2^l)) = z.addr
  rw [Fin.ext_iff]
  change _ ↔ v/2^b = z.addr.val
  have pval : z.Contains (binaryFraction v (l+b)) ↔ z.Contains (r.coordinate f) := by
    obtain ⟨lo,hi⟩ := r.coordinate_prefix (blocks a l) f
    rw [←pow_mul,blocks_exact r.positive] at lo hi
    change (v:ℝ) ≤ r.coordinate f * (2:ℝ)^(l+b) at lo
    change r.coordinate f * (2:ℝ)^(l+b) < (v:ℝ)+1 at hi
    rw [binaryFraction_mem z (show z.len ≤ l+b by dsimp [l]; omega)]
    simp only [show l+b-z.len=b by dsimp [l]; omega]
    unfold Prefix.Contains
    rw [div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
    rw [pow_add,←mul_assoc] at lo hi
    have pos : (0:ℝ)<2^b := by positivity
    constructor
    · rintro ⟨l0,h0⟩
      have ll : (z.addr.val:ℝ)*2^b ≤ v := by exact_mod_cast l0
      have hh : (v:ℝ)+1 ≤ ((z.addr.val:ℝ)+1)*2^b := by exact_mod_cast (show v+1 ≤ (z.addr.val+1)*2^b by omega)
      exact ⟨le_of_mul_le_mul_right (ll.trans lo) pos,lt_of_mul_lt_mul_right (hi.trans_le hh) pos.le⟩
    · rintro ⟨ll,hh⟩
      have lre := (mul_le_mul_of_nonneg_right ll pos.le).trans_lt hi
      have hre := lo.trans_lt (mul_lt_mul_of_pos_right hh pos)
      have ln : z.addr.val *2^b < v+1 := by exact_mod_cast lre
      have hn : v < (z.addr.val+1)*2^b := by exact_mod_cast hre
      omega
  rw [←pval,binaryFraction_mem z (show z.len ≤ l+b by dsimp [l]; omega),
    show l+b-z.len=b by dsimp [l]; omega, ←Nat.le_div_iff_mul_le (by positivity), ←Nat.div_lt_iff_lt_mul (by positivity)]
  omega

/-- The exact dyadic prefix count on each shifted degree-limited space. -/
theorem radix_cell_count (co : Pairwise fun i j => IsCoprime (p i).polynomial (p j).polynomial)
    (z : Fin s → Prefix) (h : Poly 2) {m t : ℕ}
    (size : (∑ i, (z i).len)+t=m) (loss : (∑ i, (e i-1))≤t) :
    Fintype.card {f : ↥(boundedPolys 2 m) // ∀ i, (z i).Contains ((p i).coordinate (h+f))} = 2^t := by
  let k := fun i => blocks (e i) (z i).len
  let b := fun i => extra (e i) (z i).len
  let B := ∑ i, b i
  let L := wholeLength (e:=e) k
  have le : B≤t := (sum_le_sum fun i _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ (p i).positive)).trans loss
  have decomp : L=(∑ i,(z i).len)+B := by
    simp only [L,wholeLength,k,blocks_exact (p _).positive, sum_add_distrib,B,b]
  have fits : L≤m := by omega
  let crt := radixCRT p co k fits h
  let Y := ((i : Fin s) → BinaryWord (b i)) × (Fin (m-L) → ZMod 2)
  let fwd (f : {f : ↥(boundedPolys 2 m) // ∀ i, (z i).Contains ((p i).coordinate (h+f))}) : Y :=
    (fun i => (digitSplit _ _ (p i).positive ((crt f.val).1 i)).2,(crt f.val).2)
  let inv (y : Y) : ↥(boundedPolys 2 m) := crt.symm
    (fun i => (digitSplit _ _ (p i).positive).symm ((z i).addr,y.1 i),y.2)
  have eqv : ∀ i (f : ↥(boundedPolys 2 m)), (z i).Contains ((p i).coordinate (h+f)) ↔
      (digitSplit _ _ (p i).positive ((crt f).1 i)).1 = (z i).addr := fun i f => split_cell _ _ _
  let E : {f : ↥(boundedPolys 2 m) // ∀ i, (z i).Contains ((p i).coordinate (h+f))} ≃ Y := {
    toFun := fwd
    invFun := fun y => ⟨inv y, by intro i; apply (eqv i _).mpr; simp [inv]⟩
    left_inv := by
      intro f
      apply Subtype.ext
      apply crt.injective
      dsimp [inv,fwd]
      rw [Equiv.apply_symm_apply]
      refine Prod.ext ?_ rfl
      funext i
      apply (digitSplit _ _ (p i).positive).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext ((eqv i _).mp (f.property i)).symm rfl
    right_inv := by intro y; ext i <;> simp [fwd,inv] }
  rw [Fintype.card_congr E]
  simp only [Y,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,ZMod.card,prod_pow_eq_pow_sum,prod_const,card_univ,←pow_add]
  change 2^(B+(m-L)) = 2^t
  congr 1
  omega

end
end ConvexHoles
