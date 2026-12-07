import UniformWitnesses.Restricted
import UniformWitnesses.ApproxFibers

namespace UniformWitnesses.System
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d s : ℕ} (M : System V d s)

def otherCenters (x : V) := M.B1.filter fun B => M.center B≠x ∧ x∉B

/-- Every member of a singleton fiber outside the star has a witness in B′₁. -/
theorem outside_singletons (x : V) :
    M.F1.filter (x∉·) = ((M.otherCenters x).biUnion M.members)\star x d := by
  ext X
  constructor
  · intro h
    obtain ⟨h1,hx⟩ := mem_filter.mp h
    obtain ⟨B,hB,hm⟩ := mem_biUnion.mp h1
    obtain ⟨hF,sub⟩ := M.member_data hm
    have cb := M.center_mem hB hF sub
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨B,mem_filter.mpr
      ⟨hB,fun eq => hx (eq ▸ cb),fun hb => hx (sub hb)⟩,hm⟩,
      fun hs => hx (mem_filter.mp hs).2⟩
  · intro h
    obtain ⟨h1,hx⟩ := mem_sdiff.mp h
    obtain ⟨B,hB,hm⟩ := mem_biUnion.mp h1
    have hF := (M.member_data hm).1
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨B,(mem_filter.mp hB).1,hm⟩,
      fun h => hx (mem_filter.mpr ⟨SmallVC.Polynomial.mem_layer.mpr (M.uniform _ hF),h⟩)⟩

/-- The three disjoint contributions of the printed Corollary 2.13. -/
theorem corollary2_13 (x : V) :
    ((M.centered x).biUnion M.members).card + (((M.otherCenters x).biUnion M.members)\star x d).card
      + (M.forbiddenAway x).card ≤ (Fintype.card V-1).choose d := by
  have sub : (M.centered x).biUnion M.members ⊆ (star x d)∩M.F := by
    intro X h
    obtain ⟨B,hB,hm⟩ := mem_biUnion.mp h
    obtain ⟨bb,eq⟩ := mem_filter.mp hB
    obtain ⟨f,bs⟩ := M.member_data hm
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨SmallVC.Polynomial.mem_layer.mpr (M.uniform _ f),
      eq ▸ M.center_mem bb f bs⟩,f⟩
  have partition := card_inter_add_card_sdiff (star x d) M.F
  rw [SmallVC.Polynomial.fullStar_card] at partition
  have cap := M.restricted_capacity x
  rw [M.outside_singletons] at cap
  have := card_le_card sub
  omega

private theorem pair_loss (x : V) (hs : 1≤s) :
    (M.otherCenters x).card*(M.centered x).card ≤ (M.restrictedPairs x).card+
      (M.otherCenters x).card*(Fintype.card V)^(s-1) := by
  let all := M.centered x ×ˢ M.otherCenters x
  let bad := all.filter fun a => M.center a.2∈a.1
  have sub : all⊆M.restrictedPairs x∪bad := by
    rintro ⟨B,D⟩ h
    obtain ⟨cb,od⟩ := mem_product.mp h
    obtain ⟨b,eq⟩ := mem_filter.mp cb
    obtain ⟨d,ne,fresh⟩ := mem_filter.mp od
    by_cases cross : M.center D∈B
    · exact mem_union_right _ (mem_filter.mpr ⟨h,cross⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨b,d⟩,fun same => ne (same.symm.trans eq),eq.symm ▸ fresh,cross⟩,eq,fresh⟩)
  have count : bad.card≤(M.otherCenters x).card*(Fintype.card V)^(s-1) := by
    dsimp only [bad,all]
    rw [card_filter,sum_product_right]
    calc
      _ ≤ ∑ _∈M.otherCenters x, (Fintype.card V)^(s-1) := by
        apply sum_le_sum
        intro D _
        rw [←card_filter]
        have inc : (M.centered x).filter (M.center D∈·)⊆M.B1.filter (M.center D∈·) :=
          fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
        exact (card_le_card inc).trans ((M.through_vertex hs (M.center D)).trans
          ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)))
      _ = _ := by simp
  have hc := (card_le_card sub).trans (card_union_le ..)
  simpa [all,card_product,mul_comm] using hc.trans (Nat.add_le_add_left count _)

def pairFactor (d s : ℕ) := (2^(d-2*s)*(d-2*s).factorial)*(d.choose s)^2

/-- Lemma 2.14. Each nonmodal witness avoids the star center. Of the modal
witnesses, at most choose(n−1,s−1) contain its own center. -/
theorem lemma2_14 (x : V) {C : ℕ} (hs : 1≤s) (hd : 2*s≤d) (space : 2*(d+1)≤Fintype.card V)
    (room : 2*C≤Fintype.card V) (modal : (Fintype.card V)^s ≤ C*(M.centered x).card) :
    (M.otherCenters x).card*(Fintype.card V)^(d-s) ≤
      (2*C*pairFactor d s)*(M.forbiddenAway x).card := by
  let n := Fintype.card V
  let b := (M.otherCenters x).card
  let P := (M.restrictedPairs x).card
  have h1 := Nat.mul_le_mul_left b modal
  have h2 := Nat.mul_le_mul_left C (M.pair_loss x hs)
  have h3 := Nat.mul_le_mul_right (b*n^(s-1)) room
  have pow : n^(s-1)*n=n^s := by rw [←pow_succ,Nat.sub_add_cancel hs]
  have raw : b*n^s ≤ 2*C*P := by
    change b*n^s ≤ b*(C*(M.centered x).card) at h1
    change C*(b*(M.centered x).card) ≤ C*(P+b*n^(s-1)) at h2
    change 2*C*(b*n^(s-1)) ≤ n*(b*n^(s-1)) at h3
    rw [show n*(b*n^(s-1))=b*(n^(s-1)*n) by ring,pow] at h3
    nlinarith only [h1,h2,h3]
  have union := M.forbidden_incidence_power (P:=M.restrictedPairs x) (filter_subset ..) hd space
  change P*n^(d-2*s)≤pairFactor d s*(M.forbiddenAway x).card at union
  calc
    _ = (b*n^s)*n^(d-2*s) := by rw [Nat.mul_assoc,←pow_add,show s+(d-2*s)=d-s by omega]
    _ ≤ (2*C*P)*n^(d-2*s) := Nat.mul_le_mul_right _ raw
    _ = (2*C)*(P*n^(d-2*s)) := Nat.mul_assoc ..
    _ ≤ (2*C)*(pairFactor d s*(M.forbiddenAway x).card) := Nat.mul_le_mul_left _ union
    _ = _ := by ring

end
end UniformWitnesses.System
