import AlmostNets.ShiftedCells

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section
variable {q t d : ℕ} [Fact q.Prime]

private def splitAddresses (B : BasicBox q d) (ht : 0<t) :
    BlockAddresses q t (fun i => extendedBlocks t (B.depth i)) ≃
      (∀ i, Fin (q^(B.depth i))) × (∀ i, Fin (q^(extraDigits t (B.depth i)))) where
  toFun a := (fun i => (splitBlockAddress q ht _ (a i)).1,fun i => (splitBlockAddress q ht _ (a i)).2)
  invFun a := fun i => (splitBlockAddress q ht _).symm (a.1 i,a.2 i)
  left_inv a := by funext i; simp
  right_inv a := by ext <;> simp

private def prescribedFiber {X A U : Type*} (e : X ≃ A × U) (a : A)
    (H : X → Prop) (iffA : ∀ x, H x ↔ (e x).1=a) : {x // H x} ≃ U where
  toFun x := (e x).2
  invFun u := ⟨e.symm (a,u),(iffA _).mpr (by simp)⟩
  left_inv x := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext ((iffA _).mp x.property).symm rfl
  right_inv u := by simp

/-- The exact number of elements of a shifted polynomial sample in a real
half-open q-adic box. The degree-headroom condition allows the final partial
p-adic digit in each coordinate to be completed. -/
theorem translated_box_count (p : Fin d → Radix q t) (hp : CoprimeRadices p)
    (ht : 0<t) (B : BasicBox q d) (m : ℕ) (hm : B.level+d*t≤m) (h : Poly q) :
    Fintype.card {u : ↥(boundedPolys q m) // radicalPoint p (h+u) ∈ B.carrier}
      = q^(m-B.level) := by
  let k := fun i => extendedBlocks t (B.depth i)
  let e := ∑ i, extraDigits t (B.depth i)
  have level : canonicalLevel t k=B.level+e := by
    simp only [canonicalLevel,k,extendedBlocks_depth ht,Finset.sum_add_distrib,BasicBox.level,e]
  have extra : e≤d*t := by
    calc
      e ≤ ∑ _ : Fin d, t := Finset.sum_le_sum fun i _ => Nat.sub_le ..
      _ = _ := by simp
  have bound : canonicalLevel t k≤m := by omega
  let equiv := ((shiftedCellsEquiv p k hp bound h).trans
    ((splitAddresses B ht).prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
  have iffA (u : ↥(boundedPolys q m)) :
      radicalPoint p (h+u) ∈ B.carrier ↔ (equiv u).1=B.address := by
    change (∀ i, _ ∈ Set.Ico _ _) ↔ (fun i =>
      (splitBlockAddress q ht _ (cellAddress p k (h+u) i)).1)=B.address
    rw [funext_iff]
    exact forall_congr' fun i => (p i).coordinate_short_cell _ _ _
  rw [Fintype.card_congr (prescribedFiber equiv B.address _ iffA),Fintype.card_prod,
    Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  simp only [Fintype.card_fin,Finset.prod_pow_eq_pow_sum,←pow_add]
  congr 1
  change e+(m-canonicalLevel t k)=m-B.level
  omega

theorem good_box_count (p : Fin d → Radix q t) (hp : CoprimeRadices p) (ht : 0<t)
    (n : ℕ) (B : BasicBox q d) (hn : B.level=n) :
    Fintype.card {u : ↥(boundedPolys q (n+d*t)) // radicalPoint p u ∈ B.carrier} = q^(d*t) := by
  simpa [hn] using translated_box_count p hp ht B (n+d*t) (by omega) 0

theorem coarse_box_count (p : Fin d → Radix q t) (hp : CoprimeRadices p) (ht : 0<t)
    {n : ℕ} (bound : 2*(d*t)≤n) (B : BasicBox q d) (hn : B.level=n-2*(d*t)) (h : Poly q) :
    Fintype.card {u : ↥(boundedPolys q (n-d*t)) // radicalPoint p (h+u) ∈ B.carrier} = q^(d*t) := by
  have he : n-d*t-B.level=d*t := by omega
  simpa only [he] using translated_box_count p hp ht B (n-d*t) (by omega) h

end
end AlmostNets
