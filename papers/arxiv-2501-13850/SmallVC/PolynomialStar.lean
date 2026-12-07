import SmallVC.PolynomialSaturation

namespace SmallVC.Polynomial
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def fullStar (v : α) (d : ℕ) : Finset (Finset α) := (layer α (d+1)).filter (v∈·)

theorem fullStar_card (v : α) (d : ℕ) : (fullStar v d).card = (Fintype.card α-1).choose d := by
  let base := (univ.erase v).powersetCard d
  have shape : base.image (insert v) = fullStar v d := by
    ext X
    constructor
    · rintro h
      obtain ⟨U,hu,rfl⟩ := mem_image.mp h
      obtain ⟨sub,size⟩ := mem_powersetCard.mp hu
      have fresh : v∉U := fun mv => (mem_erase.mp (sub mv)).1 rfl
      exact mem_filter.mpr ⟨mem_layer.mpr (by rw [card_insert_of_notMem fresh,size]),mem_insert_self ..⟩
    · intro h
      obtain ⟨size,hv⟩ := mem_filter.mp h
      have sz := mem_layer.mp size
      refine mem_image.mpr ⟨X.erase v,mem_powersetCard.mpr ⟨fun x hx =>
        mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩,?_⟩,insert_erase hv⟩
      rw [card_erase_of_mem hv,sz]; omega
  have inj : Set.InjOn (fun S : Finset α => insert v S) (base : Set (Finset α)) := by
    intro U hu W hw eq
    have a : v∉U := fun mv => (mem_erase.mp ((mem_powersetCard.mp hu).1 mv)).1 rfl
    have b : v∉W := fun mv => (mem_erase.mp ((mem_powersetCard.mp hw).1 mv)).1 rfl
    simpa [a,b] using congrArg (fun S : Finset α => S.erase v) eq
  rw [←shape,card_image_of_injOn inj]
  simp [base,card_erase_of_mem]

omit [Fintype α] in
private theorem exchange_reaches (v : α) (d : ℕ) (P : Finset α → Prop)
    (step : ∀ U, P U → U.card=d → v∉U → ∀ x∈U, ∀ y, y∉U → y≠v → P (insert y (U.erase x)))
    (T : Finset α) (tc : T.card=d) (tv : v∉T) (U : Finset α) (uc : U.card=d) (uv : v∉U)
    (start : P U) : P T := by
  by_cases sub : T⊆U
  · exact (eq_of_subset_of_card_le sub (by omega)) ▸ start
  · obtain ⟨y,yt,yu⟩ := Finset.not_subset.mp sub
    have notSub : ¬U⊆T := fun h => sub (eq_of_subset_of_card_le h (by omega) ▸ Subset.rfl)
    obtain ⟨x,xu,xt⟩ := Finset.not_subset.mp notSub
    have yv : y≠v := fun h => tv (h ▸ yt)
    let V := insert y (U.erase x)
    have fresh : y∉U.erase x := fun h => yu (mem_of_mem_erase h)
    have vc : V.card=d := by dsimp only [V]; rw [card_insert_of_notMem fresh,card_erase_of_mem xu]; have := card_pos.mpr ⟨x,xu⟩; omega
    have vv : v∉V := by simp [V,Ne.symm yv,uv]
    exact exchange_reaches v d P step T tc tv V vc vv (step U start uc uv x xu y yu yv)
termination_by (T\U).card
decreasing_by
  have sml : T\(insert y (U.erase x)) ⊂ T\U := by
    apply ssubset_of_subset_of_ne
    · intro t ht
      obtain ⟨tm,n⟩ := mem_sdiff.mp ht
      refine mem_sdiff.mpr ⟨tm,fun h => n (mem_insert_of_mem ?_)⟩
      exact mem_erase.mpr ⟨fun eq => xt (eq ▸ tm),h⟩
    · intro eq
      have hy : y∈T\(insert y (U.erase x)) := eq ▸ (mem_sdiff.mpr ⟨yt,yu⟩)
      exact (mem_sdiff.mp hy).2 (mem_insert_self ..)
  exact card_lt_card sml

/-- Equality in Claim 4.2. Following the saturated private faces through
single-vertex exchanges forces a common center for all members. -/
theorem topRows_eq_iff_star {F : Finset (Finset α)} {B : Finset α→Finset α} {d : ℕ}
    (uni : Uniform F (d+1)) (miss : ∀ A∈F, Missing F A (B A))
    (large : d+1≤Fintype.card α) :
    (topRows F B d).card=(Fintype.card α-1).choose d ↔
      ∃ v : α, topRows F B d = fullStar v d := by
  constructor
  · intro eq
    obtain ⟨all,sat⟩ := topRows_saturated uni miss large eq
    have sz (A) (h : A∈F) : (B A).card=d :=
      (mem_filter.mp (show A∈topRows F B d by rw [all]; exact h)).2
    have nonempty : F.Nonempty := by
      apply card_pos.mp
      rw [←all,eq]
      exact Nat.choose_pos (by omega)
    obtain ⟨A,af⟩ := nonempty
    obtain ⟨v,one⟩ := card_eq_one.mp (show (A\B A).card=1 by
      rw [card_sdiff_of_subset (miss A af).1,uni A af,sz A af]; omega)
    have hv : v∈A\B A := one ▸ mem_singleton_self v
    have av := (mem_sdiff.mp hv).1
    have vb := (mem_sdiff.mp hv).2
    have Aeq : insert v (B A)=A := by
      apply eq_of_subset_of_card_le (insert_subset av (miss A af).1)
      rw [card_insert_of_notMem vb,uni A af,sz A af]
    let P (U : Finset α) := insert v U ∈F ∧ B (insert v U)=U
    have advance (U : Finset α) (pu : P U) (uc : U.card=d) (uv : v∉U)
        (x : α) (xu : x∈U) (y : α) (yu : y∉U) (yv : y≠v) : P (insert y (U.erase x)) := by
      obtain ⟨old,oldB⟩ := pu
      let V := insert y (U.erase x)
      let X := insert v V
      let Q := insert v (U.erase x)
      have yc : y∉U.erase x := fun h => yu (mem_of_mem_erase h)
      have vc : V.card=d := by dsimp only [V]; rw [card_insert_of_notMem yc,card_erase_of_mem xu]; have := card_pos.mpr ⟨x,xu⟩; omega
      have xv : v∉V := by simp [V,Ne.symm yv,uv]
      have xc : X.card=d+1 := by dsimp only [X]; rw [card_insert_of_notMem xv,vc]
      have qv : v∉U.erase x := fun h => uv (mem_of_mem_erase h)
      have qc : Q.card=d := by dsimp only [Q]; rw [card_insert_of_notMem qv,card_erase_of_mem xu]; have := card_pos.mpr ⟨x,xu⟩; omega
      have qsub : Q⊆X := insert_subset_insert _ (subset_insert ..)
      have oldsub : Q⊆insert v U := insert_subset_insert _ (erase_subset ..)
      have inside : X∈F := by
        by_contra out
        obtain ⟨W,wf,bw⟩ := sat X (mem_sdiff.mpr ⟨mem_layer.mpr xc,out⟩) Q (mem_powersetCard.mpr ⟨qsub,qc⟩)
        have same := (miss W wf).unique_superset uni wf old (sz W wf) (bw ▸ oldsub)
        have qeq : Q=U := bw.symm.trans ((congrArg B same).trans oldB)
        exact uv (qeq ▸ mem_insert_self v (U.erase x))
      let Y := insert y U
      have ycard : Y.card=d+1 := by dsimp only [Y]; rw [card_insert_of_notMem yu,uc]
      have out : Y∉F := by
        intro hf
        have same := (miss _ old).unique_superset uni old hf (sz _ old)
          (by rw [oldB]; exact subset_insert y U)
        have vm : v∈Y := same ▸ mem_insert_self v U
        exact (mem_insert.mp vm).elim (fun h => yv h.symm) uv
      have vy : V⊆Y := insert_subset_insert _ (erase_subset ..)
      obtain ⟨W,wf,bw⟩ := sat Y (mem_sdiff.mpr ⟨mem_layer.mpr ycard,out⟩) V (mem_powersetCard.mpr ⟨vy,vc⟩)
      have same := (miss W wf).unique_superset uni wf inside (sz W wf) (bw ▸ (subset_insert v V))
      exact ⟨inside,(congrArg B same).symm.trans bw⟩
    refine ⟨v,?_⟩
    symm
    apply eq_of_subset_of_card_le ?_ (by rw [eq,fullStar_card])
    intro X hx
    obtain ⟨siz,vx⟩ := mem_filter.mp hx
    have szX := mem_layer.mp siz
    have p0 : P (B A) := by dsimp only [P]; rw [Aeq]; exact ⟨af,rfl⟩
    have p := exchange_reaches v d P advance (X.erase v) (by rw [card_erase_of_mem vx,szX]; omega)
      (by simp) (B A) (sz A af) vb p0
    rw [all]
    simpa [insert_erase vx] using p.1
  · rintro ⟨v,eq⟩
    rw [eq,fullStar_card]

end
end SmallVC.Polynomial
