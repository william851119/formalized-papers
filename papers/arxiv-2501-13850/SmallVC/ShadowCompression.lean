import SmallVC.Basic
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Order.Interval.Finset.Fin

namespace SmallVC
open Finset Finset.Colex UV
open scoped FinsetFamily Classical
noncomputable section

variable {n r : ℕ}

private def earlier (A : Finset (Fin n)) : ℕ :=
  (univ.filter fun B : Finset (Fin n) => toColex B < toColex A).card

private theorem earlier_lt {A B : Finset (Fin n)} (h : toColex A < toColex B) :
    earlier A < earlier B := by
  apply card_lt_card
  apply ssubset_of_subset_of_ne
  · intro X hx
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hx).2).trans h⟩
  · intro eq
    have mem : A ∈ (univ.filter fun X : Finset (Fin n) => toColex X < toColex B) := by simp [h]
    rw [←eq] at mem
    simp at mem

private def weight (F : Finset (Finset (Fin n))) : ℕ := ∑ A ∈ F, earlier A

private structure Forward (U V : Finset (Fin n)) : Prop where
  disj : Disjoint U V
  size : U.card=V.card
  u : U.Nonempty
  v : V.Nonempty
  top : U.max' u<V.max' v

/-- Pair each old member with exactly the row it supplies after a compression.
Every moved row has smaller colex rank. -/
private theorem weight_lt {F : Finset (Finset (Fin n))} {U V : Finset (Fin n)}
    (h : Forward U V) (changes : ¬IsCompressed U V F) : weight (𝓒 U V F)<weight F := by
  let move (A : Finset (Fin n)) := if compress U V A∈F then A else compress U V A
  have image_eq : F.image move = 𝓒 U V F := by
    ext A
    rw [mem_image,mem_compression]
    constructor
    · rintro ⟨B,hb,rfl⟩
      by_cases already : compress U V B∈F
      · exact Or.inl (by simp [move,already,hb])
      · exact Or.inr (by simp [move,already]; exact ⟨B,hb,rfl⟩)
    · rintro (⟨ha,hc⟩ | ⟨ha,B,hb,rfl⟩)
      · exact ⟨A,ha,by simp [move,hc]⟩
      · exact ⟨B,hb,by simp [move,ha]⟩
  have inj : (F : Set _).InjOn move := card_image_iff.mp (by rw [image_eq,card_compression])
  have moved : ∃ A∈F, move A≠A := by
    by_contra! fixed
    apply changes
    simpa [IsCompressed,←image_eq] using (image_congr fixed : F.image move=F.image id)
  have improves (A : Finset (Fin n)) (ne : move A≠A) : earlier (move A)<earlier A := by
    have change : compress U V A∉F := fun g => ne (by simp [move,g])
    simp only [move,if_neg change] at ne ⊢
    exact earlier_lt (Finset.UV.toColex_compress_lt_toColex h.top ne)
  unfold weight
  rw [←image_eq,sum_image inj]
  apply sum_lt_sum
  · intro A _
    by_cases moves : move A=A
    · simp [moves]
    · exact (improves _ moves).le
  · obtain ⟨A,ha,diff⟩ := moved
    exact ⟨A,ha,improves A diff⟩

/-- Choose a smallest available exchange. Deleting one point on each
side gives a shorter exchange, hence the lower shadow cannot increase. -/
private theorem shadow_exchange {F : Finset (Finset (Fin n))} {U V : Finset (Fin n)}
    (h : Forward U V) (shorter : ∀ u v, Forward u v → u.card<U.card → IsCompressed u v F) :
    (∂ (𝓒 U V F)).card ≤ (∂ F).card := by
  apply card_shadow_compression_le
  intro x hx
  have ux := card_erase_of_mem hx
  by_cases singleton : U.card=1
  · obtain ⟨y,hy⟩ := h.v
    have u0 : U.erase x=∅ := card_eq_zero.mp (by omega)
    have v0 : V.erase y=∅ := card_eq_zero.mp (by rw [card_erase_of_mem hy,←h.size,singleton])
    exact ⟨y,hy,by rw [u0,v0]; exact isCompressed_self _ _⟩
  · let z := V.max' h.v
    have zv : z∈V := max'_mem _ _
    have two : 2≤U.card := by have := h.u.card_pos; omega
    have non : (V.erase z).Nonempty := card_pos.mp (by rw [card_erase_of_mem zv,←h.size]; omega)
    obtain ⟨y,hy⟩ := non
    obtain ⟨yz,yv⟩ := mem_erase.mp hy
    have nu : (U.erase x).Nonempty := card_pos.mp (by omega)
    have nv : (V.erase y).Nonempty := ⟨z,mem_erase.mpr ⟨yz.symm,zv⟩⟩
    refine ⟨y,yv,shorter _ _ ⟨h.disj.mono (erase_subset ..) (erase_subset ..),
      by rw [ux,card_erase_of_mem yv,h.size], nu,nv,?_⟩ (card_erase_lt_of_mem hx)⟩
    exact (max'_le _ _ _ fun a ha => le_max' U a (mem_of_mem_erase ha)).trans_lt
      (h.top.trans_le (le_max' _ z (mem_erase.mpr ⟨yz.symm,zv⟩)))

/-- One step of Kruskal–Katona, in the finite colex form used for the
terminal family in the polynomial argument. -/
theorem colex_shadow_le {F C : Finset (Finset (Fin n))} (uni : Uniform F r)
    (size : C.card ≤ F.card) (seg : IsInitSeg C r) : (∂ C).card ≤ (∂ F).card := by
  obtain ⟨G,sub,cardG⟩ := exists_subset_card_eq size
  let options := (univ : Finset (Finset (Finset (Fin n)))).filter
    fun H => H.card=C.card ∧ Uniform H r ∧ (∂ H).card≤(∂ F).card
  have seed : G ∈ options := mem_filter.mpr ⟨mem_univ _,
    cardG,fun A ha => uni A (sub ha),card_le_card (shadow_monotone sub)⟩
  obtain ⟨H,hH,minimal⟩ := options.exists_min_image weight ⟨G,seed⟩
  obtain ⟨hc,hu,hs⟩ := (mem_filter.mp hH).2
  have sized : (H : Set (Finset (Fin n))).Sized r := fun _ h => hu _ h
  have all_fixed : ∀ U V, Forward U V → IsCompressed U V H := by
    by_contra! bad
    obtain ⟨u,v,valid,unfixed⟩ := bad
    let exchanges := (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun p => Forward p.1 p.2 ∧ ¬IsCompressed p.1 p.2 H
    have entry : (u,v)∈exchanges := mem_filter.mpr ⟨mem_univ _,valid,unfixed⟩
    obtain ⟨⟨U,V⟩,he,least⟩ := exchanges.exists_min_image (fun p => p.1.card) ⟨_,entry⟩
    obtain ⟨forward,changed⟩ := (mem_filter.mp he).2
    have small := shadow_exchange forward (F:=H) (by
      intro a b ok less
      by_contra no
      exact less.not_ge (least (a,b) (mem_filter.mpr ⟨mem_univ _,ok,no⟩)))
    have good : 𝓒 U V H ∈ options := mem_filter.mpr ⟨mem_univ _,(card_compression ..).trans hc,
      fun A ha => sized.uvCompression forward.size ha,small.trans hs⟩
    exact (weight_lt forward changed).not_ge (minimal _ good)
  have init : IsInitSeg H r := by
    apply Finset.UV.isInitSeg_of_compressed sized
    rintro U V ⟨dis,sz,nu,nv,top⟩
    exact all_fixed U V ⟨dis,sz,nu,nv,top⟩
  have eq : H=C := by
    rcases init.total seg with fwd|rev
    · exact eq_of_subset_of_card_le fwd hc.ge
    · exact (eq_of_subset_of_card_le rev hc.le).symm
  simpa [eq] using hs

/-- If the r-uniform family is at least as large as a complete layer on
m points, its shadow contains at least as many faces as that layer's shadow. -/
theorem integer_shadow_lower {m : ℕ} {F : Finset (Finset (Fin n))}
    (hr : 0<r) (rm : r≤m) (mn : m≤n) (uni : Uniform F r) (size : m.choose r≤F.card) :
    m.choose (r-1) ≤ (∂ F).card := by
  let P : Finset (Fin n) := (range m).attachFin (fun j hj => (mem_range.mp hj).trans_le mn)
  have cp : P.card=m := by simp [P]
  have memP (j : Fin n) : j∈P ↔ j.val<m := by simp [P]
  have initial : IsInitSeg (P.powersetCard r) r := by
    refine ⟨Set.sized_powersetCard _ _,?_⟩
    intro A B ha smaller
    obtain ⟨ap,_⟩ := mem_powersetCard.mp ha
    refine mem_powersetCard.mpr ⟨?_,smaller.2⟩
    intro j hj
    rw [memP]
    by_cases strict : m < n
    · let v : Fin n := ⟨m,strict⟩
      exact forall_lt_mono smaller.1.le (fun y hy => (show y<v from (memP y).mp (ap hy))) j hj
    · omega
  have compare := colex_shadow_le uni (C:=P.powersetCard r) (by simpa [cp] using size) initial
  have faces : P.powersetCard (r-1) ⊆ ∂ (P.powersetCard r) := by
    intro B hb
    obtain ⟨bp,cb⟩ := mem_powersetCard.mp hb
    have room : (P\B).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset bp,cp,cb]; omega)
    obtain ⟨x,hx⟩ := room
    obtain ⟨xp,xb⟩ := mem_sdiff.mp hx
    exact mem_shadow_iff_insert_mem.mpr ⟨x,xb,mem_powersetCard.mpr
      ⟨insert_subset xp bp,by rw [card_insert_of_notMem xb,cb]; omega⟩⟩
  simpa [cp] using (card_le_card faces).trans compare

end
end SmallVC
