import BrownErdosSos.PackingPair
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Embeddings on a bounded support may be counted as unrestricted maps to it. -/
def fits (U : Finset W) : Finset (V ↪ W) := univ.filter (fun f=>supportOf f⊆U)
theorem fits_bound (U : Finset W) : (fits (V:=V) U).card≤U.card^Fintype.card V := by
  let g (x : fits (V:=V) U) (i : V) : U :=
    ⟨x.val i,(mem_filter.mp x.property).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩)⟩
  have inj : Function.Injective g := by
    intro x y eq
    apply Subtype.ext
    exact Function.Embedding.ext (fun i=>congrArg Subtype.val (congrFun eq i))
  simpa only [Fintype.card_coe,Fintype.card_fun] using Fintype.card_le_of_injective g inj

def atMost (W : Type*) [Fintype W] (R : ℕ) :=
  (range (R+1)).biUnion (fun a=>(univ : Finset W).powersetCard a)

theorem mem_atMost (T : Finset W) (R : ℕ) : T∈atMost W R ↔ T.card≤R := by
  simp [atMost,Nat.lt_succ_iff]

theorem card_atMost (R : ℕ) (pos : 0<Fintype.card W) :
    (atMost W R).card≤(R+1)*(Fintype.card W)^R := by
  apply (card_biUnion_le ..).trans
  have one (a : ℕ) (ha : a∈range (R+1)) : ((univ : Finset W).powersetCard a).card≤Fintype.card W^R := by
    rw [card_powersetCard,card_univ]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right pos (Nat.lt_succ_iff.mp (mem_range.mp ha)))
  simpa using sum_le_card_nsmul _ _ _ one

omit [Fintype W] in
theorem labels_size (Q : Finset (V ↪ W)) : (labels Q).card≤Q.card*Fintype.card V := by
  exact (card_biUnion_le ..).trans_eq (by simp [supportOf])

/-- With the rooted labels fixed, choose at most R new labels, then one of a bounded
number of systems of embeddings on the resulting support. -/
theorem rooted_count (F : Finset (Finset (V ↪ W))) (Q : Finset (V ↪ W)) (R : ℕ)
    (pos : 0<Fintype.card W) (bound : ∀M∈F,(labels M\labels Q).card≤R) :
    F.card ≤ ((R+1)*2^((Q.card*Fintype.card V+R)^Fintype.card V))*(Fintype.card W)^R := by
  let all := atMost W R
  let options (T : Finset W) := (fits (V:=V) (labels Q∪T)).powerset
  have cover : F⊆all.biUnion options := by
    intro M hM
    let E := labels M\labels Q
    refine mem_biUnion.mpr ⟨E,(mem_atMost ..).mpr (bound M hM),mem_powerset.mpr ?_⟩
    intro f hf
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun x hx=>?_⟩
    by_cases h : x∈labels Q
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨f,hf,hx⟩,h⟩)
  have cnt := (card_le_card cover).trans (card_biUnion_le ..)
  let C := 2^((Q.card*Fintype.card V+R)^Fintype.card V)
  have each (T : Finset W) (hT : T∈all) : (options T).card≤C := by
    have space := (card_union_le (labels Q) T).trans
      (Nat.add_le_add (labels_size Q) ((mem_atMost ..).mp hT))
    exact (card_powerset ..).le.trans (Nat.pow_le_pow_right (by decide : 0<2)
      ((fits_bound ..).trans (Nat.pow_le_pow_left space _)))
  have st := cnt.trans (sum_le_card_nsmul _ _ C each)
  exact st.trans ((Nat.mul_le_mul_right C (card_atMost R pos)).trans_eq (by dsimp [C]; ac_rfl))

end
end BrownErdosSos.Packing
