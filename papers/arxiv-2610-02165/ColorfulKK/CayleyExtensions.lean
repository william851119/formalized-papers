import ColorfulKK.CliqueBlowup

namespace ColorfulKK.Cayley
open Finset
open scoped Classical
noncomputable section
variable {A : Type*} [AddCommGroup A] [DecidableEq A]

/-- In the Cayley coloring an unordered edge has color equal to the sum
of its two endpoints. -/
def shade (T : Finset A) : A := ∑ x ∈ T, x

def Rainbow (S : Finset A) : Prop := Set.InjOn (shade (A:=A)) (S.powersetCard 2)

private theorem erase_value {T : Finset A} {x : A} (hx : x ∈ T) :
    shade (T.erase x) + x = shade T := sum_erase_add T (fun a => a) hx

theorem triples_injective {S : Finset A} (h : Rainbow S) (hs : S.card ≤ 5) :
    Set.InjOn (shade (A:=A)) (S.powersetCard 3) := by
  intro U hU W hW eq
  obtain ⟨su,cu⟩ := mem_powersetCard.mp hU
  obtain ⟨sw,cw⟩ := mem_powersetCard.mp hW
  have common : (U ∩ W).Nonempty := by
    have bound := card_le_card (union_subset su sw)
    have count := card_union_add_card_inter U W
    apply card_pos.mp
    omega
  obtain ⟨x,hx⟩ := common
  obtain ⟨xu,xw⟩ := mem_inter.mp hx
  have eq' : shade (U.erase x) = shade (W.erase x) := add_right_cancel
    ((erase_value xu).trans (eq.trans (erase_value xw).symm))
  have eu : U.erase x ∈ S.powersetCard 2 := mem_powersetCard.mpr
    ⟨(erase_subset _ _).trans su, by rw [card_erase_of_mem xu,cu]⟩
  have ew : W.erase x ∈ S.powersetCard 2 := mem_powersetCard.mpr
    ⟨(erase_subset _ _).trans sw, by rw [card_erase_of_mem xw,cw]⟩
  simpa only [insert_erase xu,insert_erase xw] using congrArg (insert x) (h eu ew eq')

theorem triples_avoid (two : ∀ x : A, x+x=0) {S : Finset A} (h : Rainbow S) :
    Disjoint S ((S.powersetCard 3).image shade) := by
  apply disjoint_left.mpr
  intro c hc hit
  obtain ⟨T,hT,eq⟩ := mem_image.mp hit
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hT
  obtain ⟨x,xt,xc⟩ : ∃ x ∈ T, x ≠ c := by
    by_contra! bad
    have cap := card_le_card (show T ⊆ {c} from fun u hu => mem_singleton.mpr (bad u hu))
    simp [size] at cap
  have left : {x,c} ∈ S.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset (sub xt) (singleton_subset_iff.mpr hc),card_pair xc⟩
  have right : T.erase x ∈ S.powersetCard 2 :=
    mem_powersetCard.mpr ⟨(erase_subset _ _).trans sub,by rw [card_erase_of_mem xt,size]⟩
  have val : shade {x,c} = shade (T.erase x) := by
    rw [shade,sum_pair xc]
    have e := (erase_value xt).trans eq
    rw [←e]
    calc
      x + (shade (T.erase x) + x) = shade (T.erase x) + (x+x) := by abel
      _ = _ := by rw [two,add_zero]
  have bad := h left right val
  exact (notMem_erase x T) (bad ▸ (mem_insert_self x {c}))

theorem forbidden_card (two : ∀ x : A, x+x=0) {S : Finset A} (h : Rainbow S) (hs : S.card ≤ 5) :
    (S ∪ (S.powersetCard 3).image shade).card = S.card + S.card.choose 3 := by
  rw [card_union_of_disjoint (triples_avoid two h),card_image_of_injOn (triples_injective h hs),
    card_powersetCard]

end
end ColorfulKK.Cayley
