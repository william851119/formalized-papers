import SmallVC.NearTransversal
import SmallVC.DenseLinks
import SmallVC.UpperOptimization

namespace SmallVC
open Finset
open scoped Classical
noncomputable section

/-- Equation (3) of arXiv v2. The hypergraph formed by deleting the unique
vertex in J has at most K n missing edges, for the stated choice of scale. -/
theorem dense_transversal (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C₄ : ℝ, 1 ≤ c ∧ 0 < C₄ ∧ ∀ {n : ℕ} (s : ℕ), 1 ≤ s → s ≤ n →
      ∀ (F : Finset (Finset (Fin n))) (B : Finset (Fin n) → Finset (Fin n)),
      Uniform F (d+1) → (∀ A ∈ F, LargestMissing F A (B A)) → (n-1).choose d ≤ F.card →
      ∃ J : Finset (Fin n), J.Nonempty ∧ (J.card:ℝ) ≤ c*s ∧ ∃ K : ℝ,
        0 ≤ K ∧ K ≤ C₄*upperScale d n s ∧
        ((((univ \ J).powersetCard d) \ outsideEdges F J).card:ℝ) ≤ K*n := by
  obtain ⟨c,C,c1,cp,near⟩ := lemma3_5 d hd
  let M := ((d+3)*(d+1)+1)^(d+1)
  let A : ℝ := (d*M+1 : ℕ)
  let C₄ := C+A*c^2
  have ap : 0 ≤ A := Nat.cast_nonneg _
  have c4p : 0<C₄ := lt_of_lt_of_le cp (le_add_of_nonneg_right (mul_nonneg ap (sq_nonneg _)))
  refine ⟨c,C₄,c1,c4p,?_⟩
  intro n s hs hsn F B uni largest dense
  have hn : 1≤n := hs.trans hsn
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have dn : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
  have de : (d:ℝ)-1 ≠ 0 := (sub_pos.mpr dn).ne'
  obtain ⟨J,non,sz,hJ⟩ := near s hs hsn F B uni largest dense
  let E := outsideEdges F J
  let T := (univ \ J).powersetCard d
  have sub : E ⊆ T := by
    intro X hx
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hx
    obtain ⟨df,hit⟩ := mem_filter.mp hD
    apply mem_powersetCard.mpr
    refine ⟨sdiff_subset_sdiff (subset_univ _) (Subset.rfl),?_⟩
    have whole := card_sdiff_add_card_inter D J
    rw [hit,uni D df] at whole
    omega
  have total : T.card ≤ F.card := by
    have j := card_pos.mpr non
    dsimp [T]
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ J),card_univ,Fintype.card_fin]
    exact (Nat.choose_le_choose d (by omega)).trans dense
  have miss : (T \ E).card+E.card ≤ F.card := by
    rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
    exact total
  have missing (D) (hh : D∈F) := (largest D hh).1
  have count := sum_linkY_on hn (by omega) uni missing (claim3_2 uni largest) J non
  have projected : (∑ v∈J, ((linkY F B v).card:ℝ)) ≤ (E.card:ℝ) + A*(J.card:ℝ)^2*(n:ℝ)^(d-1) := by
    dsimp only [A,E,M]
    exact_mod_cast count
  have missR : ((T \ E).card:ℝ)+(E.card:ℝ) ≤ (F.card:ℝ) := by exact_mod_cast miss
  let u := (s:ℝ)^(-1/((d:ℝ)-1))*(n:ℝ)^((d:ℝ)-1)
  let v := (n:ℝ)^(((d:ℝ)^2-2*d)/(d-1))
  let w := (s:ℝ)^2*(n:ℝ)^((d:ℝ)-2)
  have n1 : (n:ℝ)^((d:ℝ)-1) * n = (n:ℝ)^d := by
    rw [← Real.rpow_add_one np.ne',sub_add_cancel,Real.rpow_natCast]
  have n2 : (n:ℝ)^((d:ℝ)-2) * n = (n:ℝ)^(d-1) := by
    rw [← Real.rpow_add_one np.ne',show (d:ℝ)-2+1=(d:ℝ)-1 by ring,
      ← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1≤d), Real.rpow_natCast]
  have vn : v*n = (n:ℝ)^((d:ℝ)-1/((d:ℝ)-1)) := by
    dsimp [v]
    rw [← Real.rpow_add_one np.ne']
    congr 1
    field_simp [de]
    ring
  have un : u*n = (s:ℝ)^(-1/((d:ℝ)-1))*(n:ℝ)^d := by dsimp [u]; rw [mul_assoc,n1]
  have wn : w*n = (s:ℝ)^2*(n:ℝ)^(d-1) := by dsimp [w]; rw [mul_assoc,n2]
  have up : 0≤u := by dsimp [u]; positivity
  have vp : 0≤v := by dsimp [v]; positivity
  have wp : 0≤w := by dsimp [w]; positivity
  have scale : upperScale d n s = u+v+w := rfl
  refine ⟨J,non,sz,C₄*(u+v+w),mul_nonneg c4p.le (by positivity),by rw [scale],?_⟩
  have jsq : (J.card:ℝ)^2 ≤ c^2*(s:ℝ)^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg J.card) sz 2
  have loss : A*(J.card:ℝ)^2*(n:ℝ)^(d-1) ≤ A*c^2*(w*n) := by
    rw [wn]
    calc
      _ ≤ A*(c^2*(s:ℝ)^2)*(n:ℝ)^(d-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left jsq ap) (by positivity)
      _ = _ := by ring
  rw [← un,← vn] at hJ
  change ((T \ E).card:ℝ) ≤ _
  have raw : ((T \ E).card:ℝ) ≤ (C*(u+v)+(A*c^2)*w)*n := by linarith
  refine raw.trans (mul_le_mul_of_nonneg_right ?_ np.le)
  dsimp only [C₄]
  nlinarith [mul_nonneg (mul_nonneg ap (sq_nonneg c)) (add_nonneg up vp),mul_nonneg cp.le wp]

end
end SmallVC
