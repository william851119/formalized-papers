import VertexMinor.FairFixed
import VertexMinor.ExactRank

namespace VertexMinor.Fair
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V U T : Type*}

/-- Realization is invariant under a relabelling of the prescribed vertices. -/
theorem Realizes.alongEquiv {G : SimpleGraph V} {u : U ↪ V}
    (h : Realizes G u) (e : T ≃ U) : Realizes G (e.toEmbedding.trans u) := by
  intro H
  obtain ⟨p,hp⟩ := h (H.comap e.symm)
  refine ⟨p,?_⟩
  ext i j
  have eq := congrArg (fun A : SimpleGraph U => A.Adj (e i) (e j)) hp
  simpa [comap_adj] using eq.to_iff

theorem realizes_embedding [Fintype U] {G : SimpleGraph V} {k : ℕ} (h : Universal G k)
    (t : U ↪ V) (card : Fintype.card U=k) : Realizes G t := by
  let S := (univ : Finset U).map t
  let e : U ≃ S := Equiv.ofBijective (fun i => (⟨t i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩ : S))
    ⟨fun _ _ h=>t.injective (congrArg Subtype.val h),by
      rintro ⟨v,hv⟩
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact ⟨i,rfl⟩⟩
  have sub : Realizes G (Function.Embedding.subtype (·∈S)) := h S (by simpa [S] using card)
  exact sub.alongEquiv e

/-- Lift the complementations performed inside a restriction to the ambient graph. -/
theorem realizes_from_region {G : SimpleGraph V} (u : U ↪ V) (w : T ↪ U)
    (h : Realizes (G.comap u) w) : Realizes G (w.trans u) := by
  intro H
  obtain ⟨p,hp⟩ := h H
  refine ⟨p.map u,?_⟩
  change ((atVertices G (p.map u)).comap u).comap w=H
  rwa [comap_atVertices]

def allTargets (V : Type*) [Fintype V] (k : ℕ) := (univ : Finset V).powersetCard k

theorem target_union [Fintype V] [DecidableEq V] (P : Law (SimpleGraph V)) (k : ℕ) (C : ℝ)
    (bound : ∀ S : Finset V, S.card=k →
      prob P (fun G => ¬Realizes G (Function.Embedding.subtype (·∈S)))≤C) :
    prob P (fun G=>¬Universal G k) ≤ (Fintype.card V).choose k * C := by
  let T := allTargets V k
  let E (S : T) (G : SimpleGraph V) := ¬Realizes G (Function.Embedding.subtype (·∈S.val))
  have cover : ∀G : SimpleGraph V, ¬Universal G k → ∃S:T,E S G := by
    intro G bad
    by_contra! contra
    apply bad
    intro S h
    exact Classical.not_not.mp (contra ⟨S,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩)
  calc _ ≤ prob P (fun G=>∃S:T,E S G) := prob_mono _ _ _ cover
       _ ≤ ∑S:T,prob P (E S) := prob_union_le _ _
       _ ≤ ∑_S:T,C := sum_le_sum (fun S _=>bound S.val (mem_powersetCard.mp S.prop).2)
       _ = _ := by simp [T,allTargets]

theorem low_count (k : ℕ) : ((lowFrequencies (Fin k)).card:ℝ)≤8*(2:ℝ)^(8*k) := by
  let A := lowFrequencies (Fin k)
  let rk (a : Pair (Fin k)→F₂) := graphRank (decode a)
  have group : ∀ a∈A,rk a∈range 8 := by simp [A,rk,lowFrequencies]
  have small (i : ℕ) (hi : i∈range 8) : ((A.filter (fun a=>rk a=i)).card:ℝ)≤(2:ℝ)^(8*k) := by
    have bound : (A.filter (fun a=>rk a=i)).card ≤ (rankClass (Fin k) i).card := by
      apply card_le_card_of_injOn decode _ (edgeCoordinates (Fin k)).injective.injOn
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    apply (Nat.cast_le.mpr bound).trans
    by_cases eq : i=0
    · subst i
      simp [rankClass_zero,one_le_pow₀ (by norm_num : (1:ℝ)≤2)]
    · apply (theorem2_2 (s:=k) (Nat.pos_of_ne_zero eq)).trans
      rw [←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have le : (i:ℝ)≤8 := by exact_mod_cast (mem_range.mp hi).le
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k)]
  change (A.card:ℝ)≤_
  rw [card_eq_sum_card_fiberwise group,Nat.cast_sum]
  exact (sum_le_sum small).trans_eq (by simp)

def targetBound (n k : ℕ) : ℝ :=
  (2:ℝ)^(k.choose 2)*(8*2^(8*k)*(3/4)^(n-k)+2^(k.choose 2)*(17/32)^(n-k))

/-- A pair of independent pivot masks yields a finite bound for every prescribed target set. -/
theorem fair_target [Fintype V] [DecidableEq V] (S : Finset V) (k : ℕ) (size : S.card=k) :
    prob (graphLaw V (1/2) (by norm_num) (by norm_num))
      (fun G=>¬Realizes G (Function.Embedding.subtype (·∈S))) ≤ targetBound (Fintype.card V) k := by
  let e : S ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using size)
  let W := {j : V // j∉S}
  let part : Fin k ⊕ W ≃ V := (Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.sumCompl (·∈S))
  have cardW : Fintype.card W=Fintype.card V-k := by
    have h := Fintype.card_congr part
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  have num : Fintype.card (Pair (Fin k)→F₂)=2^(k.choose 2) := by
    rw [Fintype.card_fun,ZMod.card,Sym2.card_subtype_not_diag,Fintype.card_fin]
  have back (G : SimpleGraph V) (hh : Realizes G (Blocks.left part)) :
      Realizes G (Function.Embedding.subtype (·∈S)) := by
    convert hh.alongEquiv e using 1
    ext j
    simp [part,Blocks.left]
    rfl
  apply (prob_mono _ _ _ (fun G h hh=>h (back G hh))).trans (le_trans (fixed_failure part) ?_)
  rw [num,cardW]
  unfold targetBound
  push_cast
  gcongr
  exact low_count k

/-- The finite fair-graph estimate before taking the sharp asymptotic threshold. -/
theorem fair_finite [Fintype V] [DecidableEq V] (k : ℕ) :
    prob (graphLaw V (1/2) (by norm_num) (by norm_num)) (fun G=>¬Universal G k)
    ≤ (Fintype.card V:ℝ)^k*targetBound (Fintype.card V) k := by
  apply (target_union (V:=V) (graphLaw V (1/2) (by norm_num) (by norm_num)) k
    (targetBound (Fintype.card V) k) (fun S hs=>fair_target S k hs)).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold targetBound; positivity)
  exact_mod_cast Nat.choose_le_pow (Fintype.card V) k

end
end VertexMinor.Fair
