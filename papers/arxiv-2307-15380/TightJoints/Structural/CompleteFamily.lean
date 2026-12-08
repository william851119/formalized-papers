import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace TightJoints.Structural
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

private def faces (F : Finset (Finset V)) (k : ℕ) : Finset (Finset V) :=
  F.biUnion fun A => A.powersetCard k

private def localVertices (F : Finset (Finset V)) (S : Finset V) : Finset V :=
  (F.filter (fun A => S⊆A)).biUnion id

private theorem mem_faces (F : Finset (Finset V)) (k : ℕ) (S : Finset V) :
    S∈faces F k ↔ ∃A∈F,S⊆A ∧ S.card=k := by simp [faces]

private theorem mem_local (F : Finset (Finset V)) (S : Finset V) (x : V) :
    x∈localVertices F S ↔ ∃A∈F,S⊆A ∧ x∈A := by
  simp [localVertices,and_assoc]

private theorem local_lower {F : Finset (Finset V)} {d m k : ℕ} (dim : d≤m)
    (uniform : ∀A∈F,A.card=d)
    (co : ∀A∈F,∀i∈A,m-d+1≤(F.filter (fun B => A.erase i⊆B)).card)
    (S : Finset V) (hS : S∈faces F k) (small : k<d) : m≤(localVertices F S).card := by
  obtain ⟨A,hA,sub,size⟩ := (mem_faces ..).mp hS
  have ad := uniform A hA
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(A\S).card by rw [card_sdiff_of_subset sub,ad,size]; omega)
  obtain ⟨iA,iS⟩ := mem_sdiff.mp hi
  let R := A.erase i
  let U := localVertices F S
  have sr : S⊆R := fun x hx => mem_erase.mpr ⟨fun e => iS (e ▸ hx),sub hx⟩
  have ru : R⊆U := fun x hx => (mem_local ..).mpr ⟨A,hA,sub,erase_subset _ _ hx⟩
  have rd : R.card=d-1 := by simp [R,card_erase_of_mem iA,ad]
  have inc : F.filter (fun B => R⊆B)⊆(U\R).image (fun x => insert x R) := by
    intro B hB
    obtain ⟨bF,rb⟩ := mem_filter.mp hB
    obtain ⟨x,xr,eq⟩ := exists_eq_insert_iff.mpr ⟨rb,by rw [rd,uniform B bF]; omega⟩
    have xb : x∈B := eq ▸ mem_insert_self x R
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨(mem_local ..).mpr ⟨B,bF,sr.trans rb,xb⟩,xr⟩,eq⟩
  have big := (co A hA i iA).trans ((card_le_card inc).trans card_image_le)
  rw [card_sdiff_of_subset ru,rd] at big
  change m≤U.card
  omega

private theorem face_growth {F : Finset (Finset V)} {d m : ℕ} (dim : d≤m)
    (uniform : ∀A∈F,A.card=d)
    (co : ∀A∈F,∀i∈A,m-d+1≤(F.filter (fun B => A.erase i⊆B)).card)
    (k : ℕ) (hk : k<d) :
    (faces F k).card*(m-k)≤(faces F (k+1)).card*(k+1) := by
  apply card_mul_le_card_mul (fun S T : Finset V => S⊆T)
  · intro S hS
    obtain ⟨A,hA,sub,size⟩ := (mem_faces ..).mp hS
    let U := localVertices F S
    have su : S⊆U := fun x hx => (mem_local ..).mpr ⟨A,hA,sub,sub hx⟩
    let W := U\S
    have ws : W.card=U.card-k := by rw [card_sdiff_of_subset su,size]
    have inj : Set.InjOn (fun x => insert x S) W := by
      intro x hx y hy eq
      have equal : insert x S=insert y S := eq
      have m : x∈insert y S := equal ▸ mem_insert_self x S
      exact (mem_insert.mp m).resolve_right (mem_sdiff.mp hx).2
    have inc : W.image (fun x => insert x S)⊆(faces F (k+1)).bipartiteAbove (fun S T => S⊆T) S := by
      intro T hT
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
      obtain ⟨xU,xS⟩ := mem_sdiff.mp hx
      obtain ⟨B,bF,sb,xb⟩ := (mem_local ..).mp xU
      exact mem_filter.mpr ⟨(mem_faces ..).mpr ⟨B,bF,insert_subset xb sb,
        by rw [card_insert_of_notMem xS,size]⟩,subset_insert _ _⟩
    have top := card_le_card inc
    rw [card_image_of_injOn inj,ws] at top
    exact (Nat.sub_le_sub_right (local_lower dim uniform co S hS hk) k).trans top
  · intro T ht
    have size := ((mem_faces ..).mp ht).choose_spec.2.2
    have inc : (faces F k).bipartiteBelow (fun S T => S⊆T) T⊆T.powersetCard k := by
      intro S hS
      obtain ⟨hs,sub⟩ := mem_filter.mp hS
      exact mem_powersetCard.mpr ⟨sub,((mem_faces ..).mp hs).choose_spec.2.2⟩
    simpa [size] using card_le_card inc

/-- The Kruskal–Katona equality consequence used after Lemma 4.2. Lemma 4.3
supplies the codimension-one degrees, which give a short independent proof
by counting adjacent face sizes. -/
theorem complete_of_uniform_cofaces {F : Finset (Finset V)} {d m : ℕ} (hd : 0<d) (dim : d≤m)
    (uniform : ∀A∈F,A.card=d) (count : F.card=m.choose d)
    (co : ∀A∈F,∀i∈A,m-d+1≤(F.filter (fun B => A.erase i⊆B)).card) :
    ∃ U : Finset V,U.card=m ∧ F=U.powersetCard d := by
  let U := F.biUnion id
  have top : faces F d=F := by
    ext S
    constructor
    · intro h
      obtain ⟨A,hA,sub,size⟩ := (mem_faces ..).mp h
      exact (eq_of_subset_of_card_le sub (by rw [size,uniform A hA])) ▸ hA
    · intro h
      exact (mem_faces ..).mpr ⟨S,h,Subset.rfl,uniform S h⟩
  have bound (k : ℕ) (hk : k≤d) : (faces F k).card≤m.choose k := by
    induction hk using Nat.decreasingInduction with
    | self => rw [top]; exact count.le
    | of_succ k hk ih =>
      have b := (face_growth dim uniform co k hk).trans (Nat.mul_le_mul_right _ ih)
      rw [Nat.choose_succ_right_eq] at b
      exact Nat.le_of_mul_le_mul_right b (by omega)
  have one : faces F 1=U.image singleton := by
    ext S
    simp only [mem_faces,mem_image]
    constructor
    · rintro ⟨A,hA,sub,size⟩
      obtain ⟨x,rfl⟩ := card_eq_one.mp size
      exact ⟨x,mem_biUnion.mpr ⟨A,hA,sub (mem_singleton_self x)⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨A,hA,xa⟩ := mem_biUnion.mp hx
      exact ⟨A,hA,singleton_subset_iff.mpr xa,card_singleton _⟩
  have sizeU : U.card≤m := by
    simpa [one,card_image_of_injective _ Finset.singleton_injective] using bound 1 hd
  have ne : F.Nonempty := card_pos.mp (count ▸ Nat.choose_pos dim)
  have empty : ∅∈faces F 0 := (mem_faces ..).mpr ⟨ne.choose,ne.choose_spec,empty_subset _,rfl⟩
  have large := local_lower dim uniform co ∅ empty hd
  have size : U.card=m := sizeU.antisymm (by simpa [localVertices,U] using large)
  refine ⟨U,size,eq_of_subset_of_card_le (fun A hA => mem_powersetCard.mpr
    ⟨fun x hx => mem_biUnion.mpr ⟨A,hA,hx⟩,uniform A hA⟩) ?_⟩
  rw [card_powersetCard,size,count]

end
end TightJoints.Structural
