import EdgeInducibility.Blowup
import EdgeInducibility.CopyCounting

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W) (w : W → ℕ)

private def chooseLift (S : Finset W) (f : (v : S) → Fin (w v)) : S ↪ Σ v, Fin (w v) where
  toFun v := ⟨v.val,f v⟩
  inj' := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)

private def lifted (S : Finset W) (f : (v : S) → Fin (w v)) :=
  S.attach.map (chooseLift w S f)

omit [Fintype W] in
private theorem projected (S : Finset W) (f : (v : S) → Fin (w v)) :
    (lifted w S f).image Sigma.fst=S := by
  ext v
  constructor
  · rintro hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨b,_,rfl⟩ := mem_map.mp ha
    exact b.property
  · intro hv
    let b : S := ⟨v,hv⟩
    exact mem_image.mpr ⟨chooseLift w S f b,mem_map.mpr ⟨b,mem_attach _ _,rfl⟩,rfl⟩

private def liftIso (S : Finset W) (f : (v : S) → Fin (w v)) :
    H.induce (S:Set W) ≃g (blowup H w).induce (lifted w S f : Set (Σ v, Fin (w v))) where
  toEquiv := Equiv.ofBijective (fun v => ⟨chooseLift w S f v,mem_map.mpr ⟨v,mem_attach _ _,rfl⟩⟩) (by
    constructor
    · intro v t h; exact (chooseLift w S f).injective (congrArg Subtype.val h)
    · rintro ⟨p,hp⟩
      obtain ⟨v,_,eq⟩ := mem_map.mp hp
      exact ⟨v,Subtype.ext eq⟩)
  map_rel_iff' := Iff.rfl

private def liftCopies :
    (Σ S : copySets G H, (v : S.val) → Fin (w v)) ↪ copySets G (blowup H w) where
  toFun a := ⟨lifted w a.1.val a.2,(mem_copySets ..).mpr (by
    obtain ⟨e⟩ := (mem_copySets ..).mp a.1.property
    exact ⟨e.trans (liftIso H w _ _)⟩)⟩
  inj' := by
    rintro ⟨S,f⟩ ⟨T,g⟩ eq
    have h : lifted w S.val f=lifted w T.val g := congrArg Subtype.val eq
    have st : S=T := Subtype.ext (by simpa only [projected] using congrArg (Finset.image Sigma.fst) h)
    subst T
    congr 1
    funext v
    have mem : chooseLift w S.val f v∈lifted w S.val g := h ▸ mem_map.mpr ⟨v,mem_attach _ _,rfl⟩
    obtain ⟨u,_,eu⟩ := mem_map.mp mem
    have uv : u=v := Subtype.ext (congrArg Sigma.fst eu)
    subst u
    exact (eq_of_heq (Sigma.mk.inj_iff.mp eu).2).symm

omit [Fintype V] in
/-- Choosing one vertex in each cluster over an induced copy gives distinct
induced copies for every choice and for every original copy. -/
theorem blowup_copies :
    ∑ S∈copySets G H, ∏ v∈S,w v ≤ copies G (blowup H w) := by
  have bound := Fintype.card_le_of_embedding (liftCopies G H w)
  simp only [Fintype.card_sigma,Fintype.card_pi,Fintype.card_fin,Fintype.card_coe] at bound
  change (∑ S ∈ (copySets G H).attach, ∏ v ∈ S.val.attach, w v.val) ≤ _ at bound
  simp only [prod_attach] at bound
  rw [←sum_attach (copySets G H) (fun S => ∏ v∈S,w v)]
  exact bound

end
end EdgeInducibility
