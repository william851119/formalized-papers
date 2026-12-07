import ConvexHoles.SignatureCoordinates
import ConvexHoles.SignaturePackets
import Mathlib.Order.Interval.Finset.Fin

namespace ConvexHoles
open Finset Function
open scoped Classical
noncomputable section

theorem sorted_labeling {ι : Type*} [DecidableEq ι] (V : Finset ι) (f : ι→ℝ)
    (inj : Set.InjOn f (V:Set _)) {N : ℕ} (size : V.card=N) :
    ∃ e : Fin N ≃ ↥V,StrictMono (fun i => f (e i).val) := by
  let D := V.image f
  let ord := D.orderIsoOfFin ((card_image_of_injOn inj).trans size)
  let g : ↥V→↥D := fun x => ⟨f x.val,mem_image_of_mem _ x.property⟩
  have bij : Bijective g := by
    refine ⟨fun x y h => Subtype.ext (inj x.property y.property (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,xv,h⟩ := mem_image.mp y.property
    exact ⟨⟨x,xv⟩,Subtype.ext h⟩
  let h := Equiv.ofBijective g bij
  let e := ord.toEquiv.trans h.symm
  have same (i : Fin N) : f (e i).val=(ord i).val := congrArg Subtype.val (h.apply_symm_apply (ord i))
  refine ⟨e,fun i j lt => ?_⟩
  change f (e i).val<f (e j).val
  rw [same,same]
  exact ord.strictMono lt

/-- Realize the finite input for the sign-encoding of a divided set. The
first |A| indices are precisely color A; every remaining index is color B. -/
theorem sorted_divided_realization (A B : Finset (Space 2)) (ha : A.Nonempty) (hb : B.Nonempty)
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀a∈A,∀b∈B,L a<L b) :
    ∃ E : Space 2 ≃ₗ[ℝ] Space 2,∃ e : Fin (A.card+B.card) ≃ ↥(A∪B),
      StrictMono (fun i => E (e i).val 0) ∧
      (∀ i,(e i).val∈A ↔ i.val<A.card) ∧ (∀ i,(e i).val∈B ↔ A.card ≤ i.val) := by
  obtain ⟨E,inj,_,split⟩ := signature_coordinates A B ha hb L sep
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x a b => (sep x a x b).false)
  obtain ⟨e,mon⟩ := sorted_labeling (A∪B) (fun x => E x 0) inj (card_union_of_disjoint dis)
  let S := univ.filter (fun i => (e i).val∈A)
  have sm (i) : i∈S ↔ (e i).val∈A := by simp [S]
  have image : S.image (fun i => (e i).val)=A := by
    ext x
    constructor
    · rintro h
      obtain ⟨i,si,rfl⟩ := mem_image.mp h
      exact (sm i).mp si
    · intro hx
      let y : ↥(A∪B) := ⟨x,Finset.mem_union_left B hx⟩
      have eq : (e (e.symm y)).val=x := congrArg Subtype.val (e.apply_symm_apply y)
      exact mem_image.mpr ⟨e.symm y,(sm _).mpr (eq ▸ hx),eq⟩
  have size : S.card=A.card := by
    have h := congrArg Finset.card image
    rwa [card_image_of_injective _ (fun i j h => e.injective (Subtype.ext h))] at h
  have low {i j : Fin (A.card+B.card)} (is_ : i∈S) (ji : j ≤ i) : j∈S := by
    by_contra outside
    have right := (mem_union.mp (e j).property).resolve_left (mt (sm j).mpr outside)
    have ht := split _ ((sm i).mp is_) _ right
    exact ht.not_ge (mon.monotone ji)
  have prefix_ (i : Fin (A.card+B.card)) : i∈S ↔ i.val<A.card := by
    constructor
    · intro h
      have sub : Finset.Iic i ⊆ S := fun j v => low h (mem_Iic.mp v)
      have le := card_le_card sub
      rw [Fin.card_Iic,size] at le
      omega
    · intro small
      by_contra outside
      have sub : S⊆Finset.Iio i := fun j h => mem_Iio.mpr (lt_of_not_ge fun le => outside (low h le))
      have le := card_le_card sub
      rw [size,Fin.card_Iio] at le
      omega
  refine ⟨E,e,mon,fun i => (sm i).symm.trans (prefix_ i),?_⟩
  intro i
  have one := (sm i).symm.trans (prefix_ i)
  constructor
  · intro h
    exact le_of_not_gt (fun small => Finset.disjoint_left.mp dis (one.mpr small) h)
  · intro h
    exact (mem_union.mp (e i).property).resolve_left (fun a => h.not_gt (one.mp a))

end
end ConvexHoles
