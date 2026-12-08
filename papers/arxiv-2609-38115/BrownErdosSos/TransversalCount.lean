import BrownErdosSos.Transversal
import Mathlib.Data.Nat.Choose.Bounds

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q : ℕ}

/-- If the whole tuple uses at most k vertices, it uses at most k different
labels from Fin N even when the same label occurs in different vertex classes. -/
theorem label_cover (F : Fin q→Transversal V N) {k : ℕ} (fits : k≤N)
    (small : (imageVertices F).card≤k) :
    ∃T∈(univ : Finset (Fin N)).powersetCard k,∀i v,F i v∈T := by
  let L := (imageVertices F).image Prod.snd
  have cap : L.card≤k := card_image_le.trans small
  obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ L) cap (by simpa using fits)
  refine ⟨T,mem_powersetCard.mpr ⟨subset_univ _,size⟩,fun i v=>sub ?_⟩
  exact mem_image.mpr ⟨(v,F i v),(mem_imageVertices ..).mpr ⟨i,rfl⟩,rfl⟩

theorem tuples_over_labels (T : Finset (Fin N)) :
    (univ.filter fun F : Fin q→Transversal V N=>∀i v,F i v∈T).card≤T.card^(q*Fintype.card V) := by
  let H := univ.filter fun F : Fin q→Transversal V N=>∀i v,F i v∈T
  let code (F : H) (iv : Fin q×V) : T := ⟨F.val iv.1 iv.2,(mem_filter.mp F.prop).2 ..⟩
  have inj : Function.Injective code := by
    intro F G eq
    apply Subtype.ext
    funext i v
    exact congrArg Subtype.val (congrFun eq (i,v))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

/-- The combinatorial factor of Fact 3.15. The constant depends only on
q and the size of the old seed. The bound holds for all N ≥ qs. -/
theorem overlap_count (u : ℕ) (large : q*Fintype.card V≤N) (possible : u≤q*Fintype.card V) :
    (univ.filter fun F : Fin q→Transversal V N=>u≤vertexOverlap F).card≤
      N^(q*Fintype.card V-u)*(q*Fintype.card V)^(q*Fintype.card V) := by
  classical
  let s := q*Fintype.card V
  let k := s-u
  let U := (univ : Finset (Fin N)).powersetCard k
  let H (T : Finset (Fin N)) := univ.filter fun F : Fin q→Transversal V N=>∀i v,F i v∈T
  have union_cap (F : Fin q→Transversal V N) : (imageVertices F).card≤s := by
    have raw := card_biUnion_le (s:=(univ : Finset (Fin q))) (t:=fun i=>univ.map (embed (F i)))
    simpa [s,imageVertices] using raw
  have subset : (univ.filter fun F : Fin q→Transversal V N=>u≤vertexOverlap F)⊆U.biUnion H := by
    intro F hf
    obtain ⟨_,hu⟩ := mem_filter.mp hf
    have cap := union_cap F
    change u≤s-(imageVertices F).card at hu
    obtain ⟨T,mem,use⟩ := label_cover F (k:=k) (Nat.sub_le .. |>.trans large) (by
      dsimp [k]
      omega)
    exact mem_biUnion.mpr ⟨T,mem,mem_filter.mpr ⟨mem_univ _,use⟩⟩
  have each (T : Finset (Fin N)) (mem : T∈U) : (H T).card≤s^s := by
    apply (tuples_over_labels T).trans
    apply Nat.pow_le_pow_left
    rw [(mem_powersetCard.mp mem).2]
    exact Nat.sub_le ..
  have bound := (card_le_card subset).trans ((card_biUnion_le ..).trans (sum_le_sum each))
  simp only [U,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow N k))

end
end BrownErdosSos.Alteration
