import BoxDichotomy.SweepHistory
import Mathlib.Data.Nat.Pairing

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section
variable {n t T : ℕ} {A : ℕ→Finset (Fin n)} {site : ℕ→Fin n}

private def key : Tile ≃ ℕ := ((Equiv.refl ℕ).prodCongr Nat.pairEquiv).trans Nat.pairEquiv

private theorem life_core (H : History A site t T) (b : Tile) (reg : regular A t b)
    (used : ∃k≤T,b∈H.states k)
    (change : ∀i<T,∀v,v≠site i → (v∈A (i+1) ↔ v∈A i)) :
    ∃ S : Finset (Fin n),S.card=t ∧ ∀k≤T,b∈H.states k→S⊆b.area n∩A k := by
  let times := (range (T+1)).filter (fun k=>b∈H.states k)
  have contains (k) : k∈times ↔ k≤T ∧ b∈H.states k := by simp [times,Nat.lt_succ_iff]
  obtain ⟨u,ut,ub⟩ := used
  have has : times.Nonempty := ⟨u,(contains u).mpr ⟨ut,ub⟩⟩
  let last := times.max' has
  obtain ⟨ltime,lastIn⟩ := (contains last).mp (max'_mem _ _)
  obtain ⟨snap,eq⟩ := H.valid last ltime
  have lastNode : b∈snap.nodes := eq ▸ lastIn
  let E := (events site (b.area n) b.born last).image site
  let X := b.area n ∩ A b.born
  have budget := snap.short b lastNode
  have cap : E.card≤debt site last b := card_image_le
  have amt : 2*t≤X.card := reg
  have big := card_le_card_sdiff_add_card (s:=X) (t:=E)
  obtain ⟨S,subset,exactSize⟩ := exists_subset_card_eq (s:=X\E) (show t≤(X\E).card by omega)
  refine ⟨S,exactSize,?_⟩
  intro k kt bk v hv
  obtain ⟨was,clean⟩ := mem_sdiff.mp (subset hv)
  obtain ⟨inside,active⟩ := mem_inter.mp was
  have before : k≤last := le_max' _ k ((contains k).mpr ⟨kt,bk⟩)
  obtain ⟨cur,atK⟩ := H.valid k kt
  have unchanged := stable site (cur.born b (atK ▸ bk)) kt change (b.area n) inside
  apply mem_inter.mpr
  refine ⟨inside,(unchanged ?_).mpr active⟩
  rintro bad
  obtain ⟨j,hj,rfl⟩ := mem_image.mp bad
  apply clean
  apply mem_image_of_mem
  simp only [events,mem_filter,mem_Ico] at hj ⊢
  exact ⟨⟨hj.1.1,by omega⟩,hj.2⟩

theorem History.cover (H : History A site t T)
    (change : ∀i<T,∀v,v≠site i → (v∈A (i+1) ↔ v∈A i)) : Nonempty (Cover A T t) := by
  let regularLife := H.seen.filter (fun b=>∃k≤T,b∈H.states k)
  let alive (k : ℕ) := (H.states k).map key.toEmbedding
  refine ⟨{
    regular := regularLife.map key.toEmbedding
    region := fun id=>(key.symm id).area n
    live := alive
    covers := ?_, disjoint := ?_, convex := ?_, size := ?_, small_alone := ?_, core := ?_, budget := ?_ }⟩
  · intro k kt v _
    obtain ⟨S,rep⟩ := H.valid k kt
    obtain ⟨b,hb,hv⟩ := S.partition.covers v
    exact ⟨key b,mem_map.mpr ⟨b,rep ▸ hb,rfl⟩,by simpa using hv⟩
  · intro k kt a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    obtain ⟨S,rep⟩ := H.valid k kt
    simpa using S.partition.disj x (rep ▸ hx) y (rep ▸ hy) (fun eq=>ne (congrArg key eq))
  · intro b u v w hu hw uv vw
    have a := (in_interval u).mp hu
    have z := (in_interval w).mp hw
    exact (in_interval v).mpr ⟨a.1.trans uv,lt_of_le_of_lt vw z.2⟩
  · intro k kt b hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
    obtain ⟨S,rep⟩ := H.valid k kt
    have node : x∈S.nodes := rep ▸ hx
    have upper := (load_control site (S.born x node) kt change (x.area n)).1
    have big := S.size x node
    have short := S.short x node
    change _ ≤ load (A x.born) x.lo x.hi+debt site k x at upper
    simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    omega
  · intro k kt b hb no
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
    obtain ⟨S,rep⟩ := H.valid k kt
    have small : ¬regular A t x := fun r=>no (mem_map.mpr
      ⟨x,mem_filter.mpr ⟨H.tracked k kt x hx r,⟨k,kt,hx⟩⟩,rfl⟩)
    have single := S.alone x (rep ▸ hx) small
    simp [alive,←rep,single]
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
    obtain ⟨r,used⟩ := mem_filter.mp hx
    obtain ⟨S,sz,core⟩ := life_core H x (H.regularity x r) used change
    refine ⟨S,sz,?_⟩
    intro k kt aliveNow
    have liveX : x∈H.states k := by simpa [alive] using aliveNow
    simpa using core k kt liveX
  · rw [card_map]
    have bound := Nat.mul_le_mul_right t (card_filter_le H.seen (fun b=>∃k≤T,b∈H.states k))
    exact bound.trans (le_trans (Nat.le_add_right ..) H.charge)

theorem makeCover (ht : 0<t) (initial : A 0=∅)
    (update : ∀ k<T,∃ v : Fin n,∀ w,w≠v → (w∈A (k+1) ↔ w∈A k)) :
    Nonempty (Cover A T t) := by
  cases n with
  | zero =>
    refine ⟨⟨∅,fun _=>∅,fun _=>∅,?_,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩
    intro _ _ v
    exact v.elim0
  | succ n =>
    let site (k : ℕ) : Fin (n+1) := if h : k<T then (update k h).choose else 0
    have change (k) (hk : k<T) (v) (ne : v≠site k) : v∈A (k+1) ↔ v∈A k :=
      (update k hk).choose_spec v (by simpa [site,hk] using ne)
    exact (history ht (Nat.succ_pos _) initial change).some.cover change

end
end BoxDichotomy.Sweep
