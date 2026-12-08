import NearlyEven.CompletionModel

namespace NearlyEven.Completion
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V} {mate : V→V} {z : V}

private theorem drop_ready (D : Gadget G A B mate z) {S labels T final} (h : Ready A B mate z S labels)
    {x : V} (xa : x∈A) (subset : T⊆S) (gone : x∉T)
    (keep : ∀w∈S,w≠x→w≠mate x→w∈T)
    (one : mate x∈T→final (mate x)=1)
    (same : ∀w∈T,w∉A→w≠z→w≠mate x→final w=labels w) : Ready A B mate z T final where
  within := subset.trans h.within
  center := keep z h.center (fun e=>D.center_out (e ▸ xa)) (D.offCenter x xa).symm
  partner w wa wt := by
    have diff : w≠x := fun e=>gone (e ▸ wt)
    exact keep _ (h.partner w wa (subset wt)) (fun e=>D.mate_out wa (e ▸ xa))
      (fun e=>diff (D.distinct wa xa e))
  leafLabel w wa live := by
    by_cases eq : w=x
    · subst w; simpa [gone] using one live
    · have still : w∈T ↔ w∈S := ⟨fun hw=>subset hw,fun hw=>keep w hw eq (fun e=>D.mate_out xa (e ▸ wa))⟩
      rw [same _ live (D.mate_out wa) (D.offCenter w wa) (fun e=>eq (D.distinct wa xa e)),
        h.leafLabel w wa (subset live)]
      simp only [still]
  isolatedLabel w wt wa wy wz := by
    have ne : w≠mate x := by rintro rfl; exact wy (mem_image_of_mem mate xa)
    exact (same w wt wa wz ne).trans (h.isolatedLabel w (subset wt) wa wy wz)

private theorem column_zero (D : Gadget G A B mate z) {w x : V} (wa : w∉A) (within : w∈A∪B)
    (wz : w≠z) (xa : x∈A) (diff : w≠mate x) : edgeBit G w x=0 := by
  by_cases y : w∈A.image mate
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp y
    have ne : x≠a := by rintro rfl; exact diff rfl
    have nz : x≠z := by rintro rfl; exact D.center_out xa
    simp [edgeBit,D.leaf a ha x (mem_union_left _ xa),ne,nz]
  · simp [edgeBit,D.isolated w ((mem_union.mp within).resolve_left wa) y wz x (mem_union_left _ xa)]

private theorem advance (D : Gadget G A B mate z) {S labels} (h : Ready A B mate z S labels)
    {x : V} (xa : x∈A) (xs : x∈S) : ∃ T final, T.card<S.card ∧ Run G S labels T final ∧
      Ready A B mate z T final := by
  let y := mate x
  have ys := h.partner x xa xs
  have ne : y≠x := by intro eq; apply D.mate_out xa; change y∈A; rwa [eq]
  have yZero : labels y=0 := by simpa [xs,y] using h.leafLabel x xa ys
  have adj : G.Adj y x := (D.leaf x xa x (h.within xs)).mpr (Or.inl rfl)
  rcases bit_cases (labels x) with zero|one
  · refine ⟨S.erase x,flip G labels x,card_erase_lt_of_mem xs,.step x xs zero (.refl ..),?_⟩
    apply drop_ready D h xa (erase_subset x S) (notMem_erase x S)
    · exact fun w hw wx _=>mem_erase.mpr ⟨wx,hw⟩
    · intro _
      change labels y+edgeBit G y x=1
      simp [yZero,edgeBit,adj]
    · intro w wt wa wz wy
      simp [flip,column_zero D wa (h.within (mem_of_mem_erase wt)) wz xa wy]
  · have xStill : x∈S.erase y := mem_erase.mpr ⟨ne.symm,xs⟩
    have legal : flip G labels y x=0 := by simp [flip,edgeBit,one,adj.symm,show (1:Bit)+1=0 from rfl]
    let T := (S.erase y).erase x
    have sub : T⊆S := (erase_subset ..).trans (erase_subset ..)
    refine ⟨T,flip G (flip G labels y) x,(card_erase_lt_of_mem xStill).trans (card_erase_lt_of_mem ys),
      .step y ys yZero (.step x xStill legal (.refl ..)),?_⟩
    apply drop_ready D h xa sub (notMem_erase x (S.erase y))
    · exact fun w hw wx wy=>mem_erase.mpr ⟨wx,mem_erase.mpr ⟨wy,hw⟩⟩
    · intro hy; exact False.elim (notMem_erase y S (mem_of_mem_erase hy))
    · intro w wt wa wz wy
      have hw := h.within (sub wt)
      have wx : w≠x := fun eq=>wa (eq ▸ xa)
      have off : ¬ G.Adj y w := by simpa only [y,D.leaf x xa w hw,not_or] using And.intro wx wz
      simp only [flip,column_zero D wa hw wz xa wy,add_zero]
      simp [edgeBit,G.adj_comm w y,off]

theorem good_of_ready [Fintype V] (D : Gadget G A B mate z) (S : Finset V) (labels : V→Bit)
    (h : Ready A B mate z S labels) (even : stateParity G S labels=0) : Good G S labels := by
  induction hn : S.card using Nat.strong_induction_on generalizing S labels with
  | h n ih =>
    by_cases dis : Disjoint S A
    · exact finish_star D h dis even
    · obtain ⟨x,xs,xa⟩ := not_disjoint_iff.mp dis
      obtain ⟨T,final,lt,run,ready⟩ := advance D h xa xs
      exact run.finished (ih T.card (lt.trans_le hn.le) T final ready (run.parity.symm.trans even) rfl)

/-- Claim 2.8. The same star and matching work for every remaining R and for
all choices of edges inside A. The center's bit may take either value. -/
theorem claim2_8 [Fintype V] (D : Gadget G A B mate z) (R : Finset V) (hR : R⊆A)
    (labels : V→Bit) (leaves : ∀x∈A,labels (mate x)=if x∈R then 0 else 1)
    (isolated : ∀w∈B,w∉A.image mate→w≠z→labels w=0)
    (even : stateParity G (R∪B) labels=0) : Good G (R∪B) labels :=
  good_of_ready D _ _ (ready_initial D hR labels leaves isolated) even

end
end NearlyEven.Completion
