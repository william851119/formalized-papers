import ConvexHoles.DigitalWords

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section
variable {s : ℕ} (u : ℕ → Fin s → FormalBits)

private theorem digitalTrunc_inj (a m : ℕ)
    (indep : LinearIndependent BitField (fun j : Fin m => jetRows u (fun _ => m) j.val)) :
    Set.InjOn ((digitalExpansion u).trunc m) (digitBlock a m) := by
  intro x hx y hy eq
  let k (_ : Fin s) := m
  let z : ↥(digitBlock a m) := ⟨x,hx⟩
  let w : ↥(digitBlock a m) := ⟨y,hy⟩
  have same : (fun i => jet (k i) (indexSeries u x i))=(fun i => jet (k i) (indexSeries u y i)) := by
    funext i
    have r := congrFun eq i
    change binaryFraction ((digitalExpansion u).word m x i).val m=binaryFraction ((digitalExpansion u).word m y i).val m at r
    simp only [binaryFraction,div_left_inj' (by positivity : (2:ℝ)^m≠0),Nat.cast_inj] at r
    have word := Fin.ext r
    rw [digitalExpansion_word,digitalExpansion_word] at word
    have j := (jetWord m).injective word
    rwa [map_add,map_add,add_left_inj] at j
  change (fun i => jet (k i) (indexSeries u z.val i))=(fun i => jet (k i) (indexSeries u w.val i)) at same
  rw [jets_on_block u k a m z,jets_on_block u k a m w,add_right_inj] at same
  exact congrArg Subtype.val ((blockCoefficients a m).injective (indep.fintypeLinearCombination_injective same))

private def boxTarget (a m : ℕ) (p : Fin s → Prefix) : JetProduct (fun i => (p i).len) :=
  fun i => (jetWord (p i).len).symm (p i).addr - jet (p i).len (indexSeries u (a*2^m) i) -
    jet (p i).len (digitalShift u i)

private theorem digitalTrunc_box (a m : ℕ) (p : Fin s → Prefix) (fit : ∀ i,(p i).len≤m)
    (n : ↥(digitBlock a m)) :
    (∀ i,(p i).Contains ((digitalExpansion u).trunc m n.val i)) ↔
      digitalMap u (fun i => (p i).len) m (blockCoefficients a m n)=boxTarget u a m p := by
  let k (i : Fin s) := (p i).len
  have one (i : Fin s) : (p i).Contains ((digitalExpansion u).trunc m n.val i) ↔
      digitalMap u k m (blockCoefficients a m n) i=boxTarget u a m p i := by
    rw [BinaryExpansion.trunc,word_mem_iff _ (fit i),(digitalExpansion u).coherent (fit i),←Fin.ext_iff,digitalExpansion_word]
    rw [Equiv.apply_eq_iff_eq_symm_apply,map_add]
    have term := congrFun (jets_on_block u k a m n) i
    change jet (p i).len (indexSeries u n.val i)=_+digitalMap u k m (blockCoefficients a m n) i at term
    rw [term]
    unfold boxTarget
    constructor
    · intro h; rw [←h]; abel
    · intro h; rw [h]; abel
  exact (forall_congr' one).trans funext_iff.symm

/-- Full sequence theorem for local power-series evaluations. The two
linear hypotheses impose surjectivity of each requested mixed jet and
injectivity of the full tuple of m-digit words in an aligned block. -/
theorem digital_system_sequence {t : ℕ}
    (spans : ∀ m,t<m → ∀ k : Fin s → ℕ,(∑ i,k i)=m-t →
      Submodule.span BitField (jetRows u k '' Set.Iio m)=⊤)
    (indep : ∀ m,t<m → LinearIndependent BitField (fun j : Fin m => jetRows u (fun _ => m) j.val)) :
    ExactSequence (digitalExpansion u) t := by
  classical
  intro a m hm
  have inj := digitalTrunc_inj u a m (indep m hm)
  refine ⟨hm.le,?_,by rw [card_image_of_injOn inj,digitBlock_card],?_⟩
  · intro x hx i
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    let w := (digitalExpansion u).word m n i
    change 0≤binaryFraction w.val m ∧ binaryFraction w.val m<1
    refine ⟨by unfold binaryFraction; positivity,?_⟩
    rw [binaryFraction,div_lt_one (by positivity)]
    exact_mod_cast w.isLt
  · intro p hsum
    let k (i : Fin s) := (p i).len
    have fit (i : Fin s) : (p i).len≤m := by
      have h := single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      change (p i).len≤∑ j,(p j).len at h
      omega
    rw [filter_image,card_image_of_injOn (inj.mono (filter_subset ..))]
    let S := (digitBlock a m).filter fun n => ∀ i,(p i).Contains ((digitalExpansion u).trunc m n i)
    let E := blockCoefficients a m
    let T := {x : Fin m → BitField // digitalMap u k m x=boxTarget u a m p}
    let eqv : ↥S ≃ T := {
      toFun x := ⟨E ⟨x.val,(mem_filter.mp x.property).1⟩,
        (digitalTrunc_box u a m p fit _).mp (mem_filter.mp x.property).2⟩
      invFun x := ⟨(E.symm x.val).val,mem_filter.mpr ⟨(E.symm x.val).property,
        (digitalTrunc_box u a m p fit _).mpr (by simpa [E] using x.property)⟩⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro x; apply Subtype.ext; simp }
    exact (Nat.card_eq_finsetCard S).symm.trans ((Nat.card_congr eqv).trans
      (digitalMap_fiber u k hm.le hsum (spans m hm k hsum) _))

end
end ConvexHoles
