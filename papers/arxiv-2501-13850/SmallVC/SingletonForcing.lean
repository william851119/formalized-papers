import SmallVC.Links
import SmallVC.SingletonPetals
import SmallVC.UniformWitness

namespace SmallVC
open Finset
variable {n d : ℕ} {F : Finset (Finset (Fin n))} {B : Finset (Fin n) → Finset (Fin n)}

/-- A member tagged by a meets every family member through a a second time. -/
private theorem second_point (wit : ∀ X∈F, Missing F X (B X) ∧ (B X).card=1)
    {a : Fin n} {Y A : Finset (Fin n)} (hy : Y∈linkX F B a) (ha : A∈F) (inA : a∈A) :
    ∃ x∈Y, x∈A.erase a := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
  obtain ⟨hF,tag⟩ := mem_filter.mp hX
  obtain ⟨miss,one⟩ := wit X hF
  have singleton : B X = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr tag)
    (by simp [one])).symm
  by_contra! none
  apply miss.2 A ha
  rw [singleton]
  ext x
  by_cases eq : x=a
  · subst x
    simp [miss.1 tag,inA]
  · simp only [mem_inter,mem_singleton,eq,iff_false]
    exact fun ⟨xX,xA⟩ => none x (mem_erase.mpr ⟨eq,xX⟩) (mem_erase.mpr ⟨eq,xA⟩)

private theorem tagged_intersecting (wit : ∀ X∈F, Missing F X (B X) ∧ (B X).card=1)
    (a : Fin n) : ((linkX F B a : Finset _) : Set (Finset (Fin n))).Intersecting := by
  intro X hX Y hY
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hY
  obtain ⟨ha,tag⟩ := mem_filter.mp hA
  exact Finset.not_disjoint_iff.mpr (second_point wit hX ha ((wit A ha).1.1 tag))

/-- The center of the tagged link is forced in every member containing a. -/
private theorem forced_center (hd : 2≤d) (hn : 2*d≤n) (un : Uniform F (d+1))
    (wit : ∀ X∈F, Missing F X (B X) ∧ (B X).card=1) {a : Fin n}
    (good : 6*n^(d-2) ≤ (linkX F B a).card) :
    ∃ c, c≠a ∧ ∀ A∈F, a∈A → c∈A := by
  classical
  obtain ⟨c,center,P,sub,size,apart⟩ := lemma5_3 hd hn
    (uniform_linkX un (fun X hx => (wit X hx).1.1) a) (tagged_intersecting wit a) good
  obtain ⟨X,hX⟩ := card_pos.mp (show 0<P.card by omega)
  have neq : c≠a := fun eq => linkX_avoids (sub hX) (eq ▸ center X (sub hX))
  refine ⟨c,neq,?_⟩
  intro A ha inA
  by_contra away
  have hits (X) (hx : X∈P) : ∃ t∈X.erase c, t∈A.erase a := by
    obtain ⟨t,ht,ta⟩ := second_point wit (sub hx) ha inA
    exact ⟨t,mem_erase.mpr ⟨fun eq => away (eq ▸ (mem_erase.mp ta).2),ht⟩,ta⟩
  let rep (X : Finset (Fin n)) := if h : X∈P then (hits X h).choose else a
  have spec {X} (hx : X∈P) : rep X∈X.erase c ∧ rep X∈A.erase a := by
    simpa only [rep,dif_pos hx] using (hits X hx).choose_spec
  have inj : Set.InjOn rep (P : Set _) := by
    intro X hx Y hy eq
    by_contra ne
    exact disjoint_left.mp (apart hx hy ne) (spec hx).1 (eq ▸ (spec hy).1)
  have cap := card_le_card_of_injOn rep (fun _ hx => (spec hx).2) inj
  rw [size,card_erase_of_mem inA,un A ha] at cap
  omega

/-- Claim 5.4 and the accompanying count of members avoiding the good elements.
Good elements are those carrying at least 6 n^(d−2) chosen witnesses. -/
theorem claim5_4 (hd : 2≤d) (hn : 2*d≤n) (un : Uniform F (d+1))
    (singletons : UniformWitness F 1) :
    ∃ (G : Finset (Fin n)) (f : Fin n → Fin n),
      (∀ a∈G, f a≠a) ∧ (∀ A∈F, ∀ a∈A, a∈G → f a∈A) ∧
      (F.filter (fun A => Disjoint A G)).card ≤ 6*(n-G.card)*n^(d-2) := by
  classical
  obtain ⟨B,wit⟩ := singletons.select
  let tags (a : Fin n) := F.filter (fun A => a∈B A)
  let G := univ.filter (fun a => 6*n^(d-2) ≤ (tags a).card)
  have centers (a) (ha : a∈G) : ∃ c, c≠a ∧ ∀ A∈F, a∈A → c∈A := by
    apply forced_center hd hn un wit
    rw [card_linkX (fun X hx => (wit X hx).1.1)]
    exact (mem_filter.mp ha).2
  let f (a : Fin n) := if h : a∈G then (centers a h).choose else a
  have spec {a} (ha : a∈G) : f a≠a ∧ ∀ A∈F, a∈A → f a∈A := by
    simpa only [f,dif_pos ha] using (centers a ha).choose_spec
  refine ⟨G,f,fun _ ha => (spec ha).1,fun A ha a inA inG => (spec inG).2 A ha inA,?_⟩
  have covered : F.filter (fun A => Disjoint A G) ⊆ Gᶜ.biUnion tags := by
    intro A h
    obtain ⟨ha,dis⟩ := mem_filter.mp h
    obtain ⟨a,eq⟩ := card_eq_one.mp (wit A ha).2
    have tag : a∈B A := eq ▸ mem_singleton_self a
    exact mem_biUnion.mpr ⟨a,mem_compl.mpr (disjoint_left.mp dis ((wit A ha).1.1 tag)),
      mem_filter.mpr ⟨ha,tag⟩⟩
  calc _ ≤ _ := card_le_card covered
       _ ≤ ∑ a∈Gᶜ, (tags a).card := card_biUnion_le
       _ ≤ ∑ _∈Gᶜ, 6*n^(d-2) := by
         apply sum_le_sum
         intro a ha
         exact le_of_not_ge (fun h => mem_compl.mp ha (mem_filter.mpr ⟨mem_univ _,h⟩))
       _ = _ := by simp [card_compl,Nat.mul_comm,Nat.mul_assoc]

end SmallVC
