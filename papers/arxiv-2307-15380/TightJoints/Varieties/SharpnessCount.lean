import TightJoints.Varieties.SharpnessFaces
import TightJoints.PackingOptimality

namespace TightJoints.Extremizer
open SetTheory Projected Multiplicity Varieties Finset
open scoped Classical
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ} {V K : Type*} [Fintype V] [Field K]

private abbrev Choices (k m : Fin r→ℕ) (T : Finset V) (i : Fin r) :=
  Fin (m i) × ↥(T.powersetCard (dimension k m-k i)) × Fin ((k i).factorial*(dimension k m-k i).factorial)

private def global {T : Finset V} {i : Fin r} (x : Choices k m T i) : Label (V:=V) k m :=
  ⟨⟨i,x.1⟩,⟨x.2.1.val,mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp x.2.1.prop).2⟩⟩,x.2.2⟩

private def restrictChoice {T : Finset V} {i : Fin r} (l : Label (V:=V) k m)
    (kind : color l=i) (incl : l.2.1.val⊆T) : Choices k m T i := by
  obtain ⟨⟨j,a⟩,E,c⟩ := l
  change j=i at kind
  subst i
  exact ⟨a,⟨E.val,mem_powersetCard.mpr ⟨incl,(mem_powersetCard.mp E.prop).2⟩⟩,c⟩

private theorem global_restrict {T : Finset V} {i : Fin r} (l : Label (V:=V) k m)
    (kind : color l=i) (incl : l.2.1.val⊆T) : global (restrictChoice l kind incl)=l := by
  obtain ⟨⟨j,a⟩,E,c⟩ := l
  change j=i at kind
  subst i
  rfl

variable {t : V ↪ K} (N : Nodes t (dimension k m)) (hd : 0<dimension k m)
    (hk : ∀i,k i≤dimension k m) (T : Finset V) (size : T.card=dimension k m)
private abbrev localEdges := edgesAt (variety N hd hk) color m (point N T)
private abbrev Words := OrderedEdge (localEdges N hd hk T) color m

private theorem word_mem {V I : Type*} [Fintype I] (G : Finset (Finset V))
    (c : V→I) (m : I→ℕ) (w : OrderedEdge G c m) (a : Slots m) :
    word G c m w a∈w.1.val := (mem_filter.mp (w.2 a.1 a.2).property).1

private theorem word_onto {V I : Type*} [Fintype I] (G : Finset (Finset V))
    (c : V→I) (m : I→ℕ) (w : OrderedEdge G c m) {l : V} (hl : l∈w.1.val) :
    ∃a,word G c m w a=l := by
  rw [←word_image G c m w] at hl
  obtain ⟨a,_,eq⟩ := mem_image.mp hl
  exact ⟨a,eq⟩

private def encode (w : Words N hd hk T) (a : Slot m) : Choices k m T a.1 := by
  classical
  let v := word _ color m w a
  have inEdge : v∈w.1.val := word_mem _ color m w a
  have joint := ((mem_edgesAt ..).mp w.1.property).1
  exact restrictChoice v (word_kind ..) (incident_face_subset N hd hk size v (joint.choose_spec ⟨v,inEdge⟩).choose)

private theorem encode_spec (w : Words N hd hk T) (a : Slot m) :
    global (encode N hd hk T size w a)=word _ color m w a := by
  unfold encode
  exact global_restrict ..

private theorem missing_word_gap {V I : Type*} [Fintype I] (G : Finset (Finset V))
    (c : V→I) (m : I→ℕ) (R : I→Type*) [∀i,Fintype (R i)]
    (uniform : ∀e i,(block G c e i).card=m i) (f : OrderedEdge G c m→(a : Slots m)→R a.1)
    (inj : Function.Injective f) {bad : (a : Slots m)→R a.1} (miss : bad∉Set.range f) :
    G.card*(∏i,(m i).factorial)<∏i,(Fintype.card (R i))^(m i) := by
  calc G.card*(∏i,(m i).factorial)=Fintype.card (OrderedEdge G c m) := (ordered_count G c m uniform).symm
       _ < Fintype.card ((a : Slots m)→R a.1) := Fintype.card_lt_of_injective_of_notMem f inj miss
       _ = _ := by
         rw [Fintype.card_pi,Fintype.prod_sigma]
         apply prod_congr rfl
         intro i _
         change (∏ _ : Fin (m i),Fintype.card (R i))=_
         rw [prod_const,card_univ,Fintype.card_fin]

include size in
/-- The ordered local choices omit all words whose flats lie in one
fixed hyperplane through the joint. The strict gap is independent of
the total number of hyperplanes in the extremizing arrangement. -/
theorem extremizer_ordered_gap (proper : ∀i,k i<dimension k m) :
    (localEdges N hd hk T).card*(∏ i,(m i).factorial) <
      ∏ i,(m i*(dimension k m).factorial)^(m i) := by
  classical
  let G := localEdges N hd hk T
  have uniform (e : G) (i) : (block G color e i).card=m i := by
    have eq := ((mem_edgesAt ..).mp e.property).2 i
    convert eq using 2
    ext l
    simp [block]
  haveI : Nonempty T := (card_pos.mp (size ▸ hd)).to_subtype
  let v := Classical.arbitrary ↥T
  have forbidden (i : Fin r) (a : Fin (m i)) : ∃ z : Choices k m T i,v.val∈(global z).2.1.val := by
    let h := dimension k m-k i
    have hp : 0<h := Nat.sub_pos_of_lt (proper i)
    have sm : h-1≤(T.erase v.val).card := by rw [card_erase_of_mem v.prop,size]; omega
    obtain ⟨S,sub,sc⟩ := exists_subset_card_eq sm
    have absent : v.val∉S := fun h => (mem_erase.mp (sub h)).1 rfl
    have es : (insert v.val S).card=h := by rw [card_insert_of_notMem absent,sc]; omega
    have incl : insert v.val S⊆T := insert_subset v.prop (sub.trans (erase_subset ..))
    exact ⟨⟨a,⟨insert v.val S,mem_powersetCard.mpr ⟨incl,es⟩⟩,⟨0,Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)⟩⟩,mem_insert_self ..⟩
  let bad (a : Slot m) := (forbidden a.1 a.2).choose
  have inj : Function.Injective (encode N hd hk T size) := by
    intro w w' eq
    apply word_injective G color m
    funext a
    exact (encode_spec N hd hk T size w a).symm.trans
      ((congrArg global (congrFun eq a)).trans (encode_spec N hd hk T size w' a))
  have miss : bad∉Set.range (encode N hd hk T size) := by
    rintro ⟨w,eq⟩
    apply hyperplane_obstruction N hd hk (T:=T) v.val w.1.val _ (((mem_edgesAt ..).mp w.1.prop).1)
    intro l hl
    obtain ⟨a,ha⟩ := word_onto G color m w hl
    have same : global (bad a)=l :=
      (congrArg global (congrFun eq a)).symm.trans ((encode_spec N hd hk T size w a).trans ha)
    exact same ▸ (forbidden a.1 a.2).choose_spec
  have gap := missing_word_gap G color m (Choices k m T) uniform (encode N hd hk T size) inj miss
  have card (i : Fin r) : Fintype.card (Choices k m T i)=m i*(dimension k m).factorial := by
    simp only [Choices,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_powersetCard,size]
    rw [Nat.choose_symm (hk i)]
    exact congrArg (m i*·) (by simpa only [Nat.mul_assoc] using Nat.choose_mul_factorial_mul_factorial (hk i))
  simpa only [card] using gap

end
end TightJoints.Extremizer
