import VertexMinor.RetainedRectangle
import VertexMinor.BipartiteBlocks
import VertexMinor.RectangularMixing
import VertexMinor.RandomRank
import VertexMinor.MixingEvent

namespace VertexMinor.Bipartite
set_option backward.isDefEq.respectTransparency false
open Matrix Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private def sampleCross {n t : ℕ} (u v : Fin t ↪ Fin n) : ((U⊕V)×Fin t) ↪ ((U⊕V)×Fin n) where
  toFun
    | (.inl x,i) => (.inl x,v i)
    | (.inr y,i) => (.inr y,u i)
  inj' := by rintro ⟨(_|_),_⟩ ⟨(_|_),_⟩ h <;> simp_all [v.injective.eq_iff,u.injective.eq_iff]

private theorem transfer_at_block {n t : ℕ} {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (small : (Fintype.card U+Fintype.card V:ℝ) ≤ (pStar p)^2*t/6)
    (B : Fin n×Fin n→Bit) (room : t≤Matrix.rank (Function.curry B)) (D : U×V→Bit)
    (Bad : Matrix U V Bit→Prop) :
    prob (iidBits p hp hq ((U⊕V)×Fin n)) (fun X=>
      ∀M, (ofMatrix (Function.curry (packRect B D X))).MinorOn
        (joinSides Function.Embedding.inl Function.Embedding.inl) (ofMatrix M) → Bad M) ≤
      prob (iidBits (1/2) (by norm_num) (by norm_num) (U×V)) (fun z=>Bad (Function.curry z))+
        (2:ℝ)^(-((pStar p)^2*t/6)) := by
  obtain ⟨u,v,ok⟩ := pivot_embeddings (Function.curry B) room
  let M := kernel ((Matrix.of (Function.curry B)).submatrix u v)
  let e := sampleCross (U:=U) (V:=V) u v
  let out (X) := D+rectBit M X
  let pickX (X : (U⊕V)×Fin n→Bit) := X ∘ e
  let event (z : U×V→Bit) := Bad (Function.curry z)
  have law : push (iidBits p hp hq ((U⊕V)×Fin n)) pickX=iidBits p hp hq ((U⊕V)×Fin t) :=
    iid_subvector p hp hq e
  have realize (X : (U⊕V)×Fin n→Bit) : (ofMatrix (Function.curry (packRect B D X))).MinorOn
      (joinSides Function.Embedding.inl Function.Embedding.inl) (ofMatrix (Function.curry (out (pickX X)))) :=
    retained_minor (Function.curry (packRect B D X)) u v ok
  apply (prob_mono _ _ (fun X=>event (out (pickX X))) (fun X h=>h _ (realize X))).trans
  · rw [←prob_after_push _ pickX (fun x=>event (out x)),law,←prob_after_push _ out event]
    apply (Mixing.event_fair_le _ _).trans
    apply add_le_add_right
    simpa only [Fintype.card_fin,out] using (rectangular_mix hp hq M (kernel_unit _) D (by simpa using small))

/-- Transfer from a biased bipartite graph to a fair target rectangle using
a successful pivot sequence chosen only from the auxiliary block. -/
theorem fixed_rectangle_transfer {t : ℕ} (ht : 0<t) {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (small : (Fintype.card U+Fintype.card V:ℝ) ≤ (pStar p)^2*t/6)
    (Bad : Matrix U V Bit→Prop) :
    prob (iidBits p hp hq ((U⊕Fin (2*t))×(V⊕Fin (2*t)))) (fun H=>
      ∀M, (ofMatrix (Function.curry H)).MinorOn (joinSides Function.Embedding.inl Function.Embedding.inl)
        (ofMatrix M) → Bad M) ≤
      prob (iidBits (1/2) (by norm_num) (by norm_num) (U×V)) (fun z=>Bad (Function.curry z))+
      (2:ℝ)^(-((pStar p)^2*t/6))+2*(1-pStar p)^t := by
  let PB := iidBits p hp hq (Fin (2*t)×Fin (2*t))
  let PD := iidBits p hp hq (U×V)
  let PX := iidBits p hp hq ((U⊕V)×Fin (2*t))
  let err := prob (iidBits (1/2) (by norm_num) (by norm_num) (U×V)) (fun z=>Bad (Function.curry z))+
    (2:ℝ)^(-((pStar p)^2*t/6))
  have pos : 0≤err := add_nonneg (prob_nonneg ..) (by positivity)
  let E (H : (U⊕Fin (2*t))×(V⊕Fin (2*t))→Bit) := ∀M,
    (ofMatrix (Function.curry H)).MinorOn (joinSides Function.Embedding.inl Function.Embedding.inl) (ofMatrix M) → Bad M
  have scene (B D) :
      prob PX (fun X=>E (packRect B D X)) ≤ err + (if Matrix.rank (Function.curry B)<t then 1 else 0) := by
    split_ifs with bad
    · linarith [prob_le_one PX (fun X=>E (packRect B D X))]
    · rw [add_zero]; exact transfer_at_block hp hq small B (by omega) D Bad
  change prob _ E ≤ err+_
  rw [prob_indicator,biased_rect_expect]
  calc
    _ ≤ ∑B,PB.mass B*∑D,PD.mass D*(err + if Matrix.rank (Function.curry B)<t then 1 else 0) := by
      apply sum_le_sum; intro B _
      apply mul_le_mul_of_nonneg_left _ (PB.nonneg B)
      apply sum_le_sum; intro D _
      apply mul_le_mul_of_nonneg_left _ (PD.nonneg D)
      exact (prob_indicator PX _).symm.trans_le (scene B D)
    _ = err+prob PB (fun B=> Matrix.rank (Function.curry B)<t) := by
      simp_rw [←sum_mul,PD.total,one_mul]
      simp only [mul_add,sum_add_distrib,←sum_mul,PB.total,one_mul,prob,mul_ite,mul_one,mul_zero]
      congr 1
      apply sum_congr rfl
      intro B _
      split_ifs <;> rfl
    _ ≤ _ := add_le_add_right (rank_half ht hp hq) _
end
end VertexMinor.Bipartite
