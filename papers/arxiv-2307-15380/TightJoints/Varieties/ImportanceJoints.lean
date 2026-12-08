import TightJoints.Varieties.ImportanceFlats

namespace TightJoints.Varieties.Importance
open SetTheory Curves Finset Module
open scoped Classical
noncomputable section
variable {r : ℕ} (k m : Fin r→ℕ) (kp : ∀i,0<k i) {N : ℕ}

theorem variety_injective : Function.Injective (variety k m kp (N:=N)) := by
  intro l l' eq
  have flats : l.2.val=l'.2.val := by
    ext p
    exact (Coordinate.flatVariety_on ..).symm.trans
      ((iff_of_eq (congrArg (fun W : Variety ℚ _=> W.On p) eq)).trans (Coordinate.flatVariety_on ..))
  have dir := congrArg AffineSubspace.direction flats
  rw [label_direction,label_direction] at dir
  obtain ⟨a,u⟩ := l
  obtain ⟨b,v⟩ := l'
  change direction k m a=direction k m b at dir
  have same : a=b := by
    by_contra ne
    let j : Fin (k a.1) := ⟨0,kp _⟩
    have outside := outside_zero k m b a ne j (dir ▸ own_axis k m a j)
    simp [axes,coord,Basis.reindex_apply,Pi.basisFun_apply] at outside
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext flats)

private def slotMap (p : Site m N) : Slot m ≃ marks k m kp p :=
  Equiv.ofBijective (fun a=>⟨pick k m kp p a,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ h=>congrArg (fun z=>z.val.1) h,fun z=>by
      obtain ⟨a,_,e⟩ := mem_image.mp z.property
      exact ⟨a,Subtype.ext e⟩⟩

private def blockMap (p : Site m N) : Index k m ≃
    ((l : marks k m kp p) × Fin (variety k m kp l.val).dim) :=
  Equiv.sigmaCongr (slotMap k m kp p) fun _ => Equiv.refl _

theorem joint (p : Site m N) :
    IsJoint (variety k m kp) (point k m kp p) (marks k m kp p) := by
  let E := blockMap k m kp p
  refine ⟨(axes k m).reindex E,?_⟩
  intro l
  obtain ⟨a,rfl⟩ := (slotMap k m kp p).surjective l
  have incident : (variety k m kp (pick k m kp p a)).On (point k m kp p) :=
    (Coordinate.flatVariety_on ..).mpr (AffineSubspace.self_mem_mk' ..)
  refine ⟨incident,Coordinate.flatVariety_smooth _ _ _ _ incident,?_⟩
  intro j
  change _∈(variety k m kp (pick k m kp p a)).tangent _
  have tang : (variety k m kp (pick k m kp p a)).tangent (point k m kp p)=direction k m a :=
    (Coordinate.flatVariety_tangent _ _ _ _ incident).trans (label_direction k m kp _)
  rw [tang,Basis.reindex_apply]
  have eq : E ⟨a,j⟩=⟨slotMap k m kp p a,j⟩ := rfl
  rw [←eq,Equiv.symm_apply_apply]
  exact own_axis k m a j

theorem color_count (p : Site m N) (i : Fin r) :
    ((marks k m kp p).filter (fun l=>color k m kp l=i)).card=m i := by
  let f (j : Fin (m i)) := pick k m kp p ⟨i,j⟩
  have eq : (marks k m kp p).filter (fun l=>color k m kp l=i)=univ.image f := by
    ext l
    constructor
    · intro h
      obtain ⟨⟨c,a⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
      obtain rfl : c=i := (mem_filter.mp h).2
      exact mem_image_of_mem _ (mem_univ a)
    · rintro h
      obtain ⟨j,_,rfl⟩:=mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ (⟨i,j⟩ : Slot m)),rfl⟩
  rw [eq,card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b eq
  have h := congrArg Sigma.fst eq
  simpa [f,pick] using h

theorem site_count (N : ℕ) : Fintype.card (Site m N)=order m*N+1 := by
  simp [Site,Slot,order,Fintype.card_sigma]

private theorem mem_picked {p q : Site m N} (a : Slot m) :
    pick k m kp q a∈marks k m kp p ↔ flat k m kp p a=flat k m kp q a := by
  constructor
  · intro h
    obtain ⟨b,_,eq⟩ := mem_image.mp h
    obtain rfl : b=a := congrArg Sigma.fst eq
    exact congrArg (fun l : Label k m kp N=>l.2.val) eq
  · intro eq
    exact mem_image.mpr ⟨a,mem_univ _,congrArg (Sigma.mk a) (Subtype.ext eq)⟩

theorem central_count (a : Slot m) : markedCount (marks k m kp) (pick k m kp (N:=N) none a)=N+1 := by
  let sat (j : Fin N) : Site m N := some (a,j)
  have eq : univ.filter (fun p : Site m N => pick k m kp none a∈marks k m kp p) =
      insert none (univ.image sat) := by
    ext p
    cases p with
    | none => simp [mem_picked]
    | some v =>
      obtain ⟨b,j⟩ := v
      simp only [mem_filter,mem_univ,true_and,mem_picked,flat_eq_central]
      simp [sat,eq_comm]
  have inj : Function.Injective sat := fun _ _ h=>congrArg Prod.snd (Option.some.inj h)
  unfold markedCount
  calc
    _ = (insert none (univ.image sat)).card := by
      apply congrArg Finset.card
      ext p
      rw [←eq]
      simp only [mem_filter,mem_univ,true_and]
    _ = _ := by rw [card_insert_of_notMem (by simp [sat]),card_image_of_injective _ inj,card_univ,Fintype.card_fin]

def importance (p : Site m N) : ℕ :=
  ∏l∈marks k m kp p,markedCount (marks k m kp) l

theorem central_importance (N : ℕ) : importance k m kp (N:=N) none=(N+1)^(order m) := by
  rw [importance,marks,prod_image (fun _ _ _ _ h=>congrArg Sigma.fst h)]
  simp [central_count,Slot,order,Fintype.card_sigma]

end
end TightJoints.Varieties.Importance
