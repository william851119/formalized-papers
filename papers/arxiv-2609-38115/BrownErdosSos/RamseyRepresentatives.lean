import BrownErdosSos.RamseyColor

namespace BrownErdosSos.Ramsey
open Finset
open scoped Classical
noncomputable section
variable {X C V : Type*}

/-- Select exactly one original label for each specified value in a finite image. -/
theorem select_preimages [DecidableEq C] (S : Finset X) (f : X→C) {J : Finset C}
    (inc : J⊆S.image f) : ∃R⊆S,R.image f=J ∧ Set.InjOn f R := by
  classical
  have pre (j : ↥J) := mem_image.mp (inc j.property)
  let pick (j : ↥J) : X := (pre j).choose
  have ok (j : ↥J) : pick j∈S ∧ f (pick j)=j.val := (pre j).choose_spec
  refine ⟨univ.image pick,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (ok j).1
  · ext c
    constructor
    · intro hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      rw [(ok j).2]
      exact j.property
    · intro hc
      let j : ↥J := ⟨c,hc⟩
      exact mem_image.mpr ⟨pick j,mem_image_of_mem pick (mem_univ j),(ok j).2⟩
  · intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [(ok i).2,(ok j).2] at eq
    exact congrArg pick (Subtype.ext eq)

/-- A collection of k nonstandard sets that keeps its standard sets inside W costs
at least k colors in the local palette. -/
theorem local_repetitions (T L R : Finset X) (χ : X→C) (sub : L⊆T)
    (off : Disjoint L R) (std : ∀x∈L,∃y∈R,y∈T ∧ χ y=χ x) :
    L.card≤repetitions T χ := by
  classical
  have eq : (T\L).image χ=T.image χ := by
    apply Subset.antisymm (image_subset_image sdiff_subset)
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    by_cases h : x∈L
    · obtain ⟨y,yr,yt,yc⟩ := std x h
      exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨yt,fun yl=>disjoint_left.mp off yl yr⟩,yc⟩
    · exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,h⟩)
  have bound : (T.image χ).card≤(T\L).card := eq ▸ card_image_le
  rw [card_sdiff_of_subset sub] at bound
  unfold repetitions
  have size := card_le_card sub
  omega

/-- The supports are indexed by nonstandard sets, so equal supports retain their multiplicities. -/
def LabelFree (S : Finset X) (F : X→Finset V) (p k : ℕ) : Prop :=
  ∀L⊆S,L.card=k → p<(L.biUnion F).card

theorem claim4_3 [Fintype V] {r k : ℕ} (hk : 0<k) (room : parameter r k≤Fintype.card V)
    (χ : Finset V→ℕ) (valid : Valid r (parameter r k) (quota r k) χ)
    (R : Graph V) (F : Finset V→Finset V)
    (padded : ∀x∈sets V r\R,x⊆F x ∧ ∃y∈R,y.card=r ∧ y⊆F x ∧ χ y=χ x) :
    LabelFree (sets V r\R) F (parameter r k) k := by
  classical
  intro L sub size
  by_contra! small
  obtain ⟨W,inside,wc⟩ := extend_set (L.biUnion F) small room
  have contains (x) (hx : x∈L) : F x⊆W := fun _ h=>inside (mem_biUnion.mpr ⟨x,hx,h⟩)
  have rep := local_repetitions (W.powersetCard r) L R χ
    (fun x hx=>mem_powersetCard.mpr ⟨(padded x (sub hx)).1.trans (contains x hx),
      (mem_powersetCard.mp (mem_sdiff.mp (sub hx)).1).2⟩)
    (disjoint_left.mpr fun x hx hr=>(mem_sdiff.mp (sub hx)).2 hr)
    (fun x hx=>by
      obtain ⟨y,yr,yc,yp,eq⟩ := (padded x (sub hx)).2
      exact ⟨y,yr,mem_powersetCard.mpr ⟨yp.trans (contains x hx),yc⟩,eq⟩)
  have lim := (quota_iff wc χ).mp (valid W wc)
  omega

theorem LabelFree.simple {S : Finset X} {F : X→Finset V} {p k : ℕ}
    (ok : LabelFree S F p k) : Free (S.image F) p k := by
  classical
  intro J inc size
  obtain ⟨R,sub,eq,inj⟩ := select_preimages S F inc
  have hc := card_image_of_injOn inj
  rw [eq,size] at hc
  have lower := ok R sub hc.symm
  have v : R.biUnion F=vertices J := by
    rw [←eq,vertices]
    ext x
    simp
  simpa only [v] using lower

end
end BrownErdosSos.Ramsey
