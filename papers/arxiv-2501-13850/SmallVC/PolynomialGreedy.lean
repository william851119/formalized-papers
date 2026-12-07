import SmallVC.PolynomialRank
import SmallVC.PolynomialFaces

namespace SmallVC.Polynomial
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sets deleted after selecting the pair (Y,Z) in §4.4. -/
def incompatible (d : ℕ) (F : Finset (Finset α)) (B : Finset α→Finset α)
    (Y Z X : Finset α) : Prop :=
  d≤(Y∩X).card ∨ ∃ A∈F, A∩Y=Z ∧ A∩X=B A

/-- A complete run of the greedy algorithm. Once it stops every d-face
of the surviving family is forbidden. -/
theorem greedy_run {d : ℕ} {F : Finset (Finset α)} {B : Finset α→Finset α}
    (forbidden : Finset (Finset α)) (original : Finset (Finset α))
    (available : original⊆layer α (d+1)\F)
    (used : ∀ A∈F, (B A).card=d → B A∈forbidden)
    (M : ℕ)
    (cost : ∀ Y∈original, ∀ Z∈Y.powersetCard d, Z∉forbidden →
      (original.filter (incompatible d F B Y Z)).card≤M)
    (U : Finset (Finset α)) (within : U⊆original) :
    ∃ s, ∃ Y Z : Fin s→Finset α, ∃ T : Finset (Finset α),
      Admissible (d:=d) F B Y Z ∧ (∀ i, Y i∈U) ∧ T⊆U ∧
      (∀ X∈T, X.powersetCard d⊆forbidden) ∧ U.card≤T.card+s*M := by
  by_cases done : ∀ X∈U, X.powersetCard d⊆forbidden
  · refine ⟨0,Fin.elim0,Fin.elim0,U,?_,fun i => i.elim0,Subset.rfl,done,by simp⟩
    constructor <;> intro i <;> exact i.elim0
  · push Not at done
    obtain ⟨V,vu,notSub⟩ := done
    obtain ⟨W,wsub,unused⟩ := Finset.not_subset.mp notSub
    let D := U.filter (incompatible d F B V W)
    let U' := U\D
    have info := mem_sdiff.mp (available (within vu))
    have vc := mem_layer.mp info.1
    have wc := (mem_powersetCard.mp wsub).2
    have vD : V∈D := mem_filter.mpr ⟨vu,Or.inl (by simp [vc])⟩
    have dsub : D⊆U := filter_subset ..
    have strict : U'⊂U := ssubset_of_subset_of_ne sdiff_subset (fun e =>
      (mem_sdiff.mp (show V∈U' from e ▸ vu)).2 vD)
    have rest := greedy_run forbidden original available used M cost U' (sdiff_subset.trans within)
    obtain ⟨s,Y,Z,T,adm,selected,sub,terminal,ct⟩ := rest
    let Y' : Fin (s+1)→Finset α := Fin.cons V Y
    let Z' : Fin (s+1)→Finset α := Fin.cons W Z
    have clean (i : Fin s) : ¬incompatible d F B V W (Y i) := by
      obtain ⟨inside,notD⟩ := mem_sdiff.mp (selected i)
      exact fun h => notD (mem_filter.mpr ⟨inside,h⟩)
    have fresh (A : Finset α) (ha : A∈F) : W≠B A := fun eq =>
      unused (eq ▸ used A ha (eq ▸ wc))
    have good : Admissible (d:=d) F B Y' Z' := by
      constructor
      · exact Fin.cases info.2 adm.outside
      · exact Fin.cases vc adm.size
      · exact Fin.cases (mem_powersetCard.mp wsub).1 adm.sub
      · exact Fin.cases wc adm.zsize
      · exact Fin.cases fresh adm.newTrace
      · refine Fin.cases ?_ (fun i => ?_)
        · refine Fin.cases (fun ne => (ne rfl).elim) (fun j _ => ?_)
          exact lt_of_not_ge (fun hit => clean j (Or.inl hit))
        · refine Fin.cases (fun _ => ?_) (fun j ne => adm.separated i j (fun eq => ne (congrArg Fin.succ eq)))
          change ((Y i)∩V).card<d
          rw [inter_comm]
          exact lt_of_not_ge (fun hit => clean i (Or.inl hit))
      · refine Fin.cases ?_ (fun i => ?_)
        · refine Fin.cases (fun bad => bad.false.elim) (fun j _ A ha e h => ?_)
          exact clean j (Or.inr ⟨A,ha,e,h⟩)
        · refine Fin.cases (fun bad => (Fin.not_lt_zero _ bad).elim) (fun j ij => ?_)
          exact adm.ordered i j (Fin.succ_lt_succ_iff.mp ij)
    have dcap : D.card≤M := (card_le_card (filter_subset_filter _ within)).trans
      (cost V (within vu) W wsub unused)
    refine ⟨s+1,Y',Z',T,good,Fin.cases vu (fun i => (mem_sdiff.mp (selected i)).1),
      sub.trans sdiff_subset,terminal,?_⟩
    have eq : U'.card+D.card=U.card := by rw [show U'.card=U.card-D.card from card_sdiff_of_subset dsub,
      Nat.sub_add_cancel (card_le_card dsub)]
    rw [Nat.succ_mul]
    omega
termination_by U.card
decreasing_by exact card_lt_card strict

end
end SmallVC.Polynomial
