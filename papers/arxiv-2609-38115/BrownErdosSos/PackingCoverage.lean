import BrownErdosSos.NibbleMatching
import BrownErdosSos.PackingPruned
import BrownErdosSos.SingleEdgePacking

namespace BrownErdosSos.Packing
open Finset Filter
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r t k : ℕ}

/-- Rounding the sparsified system loses at most the requested proportion
of all t-subsets, counting only the reserved sets in selected seed copies. -/
theorem reserved_coverage (S : Seed V r t) {ε : ℝ} (pos : 0<ε)
    (sup : PrunedSupply S k (min (ε/3) (1/4))) :
    ∀ᶠ n : ℕ in atTop,∃ M : Finset (V↪Fin n),Matches S M ∧ (∀Q⊆M,¬minimalConflict S k Q) ∧
      (1-ε)*(n.choose t:ℝ)≤(combined S.J M).card := by
  let δ := min (ε/3) (1/4)
  have d0 : 0<δ := lt_min (by positivity) (by norm_num)
  have d1 : δ<1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  have de : δ≤ε/3 := min_le_left ..
  have ratio : 1-ε≤(1-δ)*(1-δ) := by nlinarith [sq_nonneg δ]
  obtain ⟨C,supply⟩ := sup
  obtain ⟨T,D₀,dpos,round⟩ := Nibble.near_perfect S.J.card k C d0 d1
  obtain ⟨D,large,event⟩ := supply T D₀
  filter_upwards [event] with n ⟨G⟩
  obtain ⟨M,legal,cover⟩ := round D large G.H G.bounds G.separated
  obtain ⟨valid,clean⟩ := G.transfer M legal
  refine ⟨M,valid,clean,?_⟩
  rw [combined_reserved S M valid,Nat.cast_mul]
  have posD : (0:ℝ)<D := by exact_mod_cast dpos.trans_le large
  have small := mul_le_mul_of_nonneg_left G.plentiful (sub_nonneg.mpr d1.le)
  have m := mul_le_mul_of_nonneg_right cover (by positivity : (0:ℝ)≤S.J.card)
  have rr := mul_le_mul_of_nonneg_right ratio (by positivity : (0:ℝ)≤n.choose t)
  apply rr.trans
  apply le_of_mul_le_mul_right (a:=(D:ℝ)) _ posD
  linarith only [small,m]

theorem lower_of_supply (S : Seed V r t) (fit : t≤r) (ht : 0<t) (hk : 2≤k)
    (strict : StrictFree S.E (r-t) t k) {ε : ℝ} (pos : 0<ε)
    (sup : PrunedSupply S k (min (ε/3) (1/4))) :
    ∀ᶠ n : ℕ in atTop,(1-ε)*S.ratio*(n.choose t:ℝ)≤xi r t k n := by
  filter_upwards [reserved_coverage S pos sup] with n ⟨M,valid,clean,coverage⟩
  have ratio : 0≤S.ratio := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (show (1-ε)*S.ratio*(n.choose t:ℝ)=S.ratio*((1-ε)*(n.choose t:ℝ)) by ring).le.trans
    ((mul_le_mul_of_nonneg_left coverage ratio).trans (finite_packing_bound fit ht hk strict M valid clean))

/-- The single-edge instance gives an arbitrarily dense partial Steiner system
whose every configuration of 2 through k edges avoids its tight vertex bound. -/
theorem steiner_of_supply (r t k : ℕ) (tr : t≤r) (hk : 2≤k) {ε : ℝ} (pos : 0<ε)
    (sup : PrunedSupply (oneEdge r t) k (min (ε/3) (1/4))) :
    ∀ᶠ n : ℕ in atTop,∃ H : Graph (Fin n),Uniform H r ∧
      (∀x : Finset (Fin n),x.card=t → (H.filter (fun e=>x⊆e)).card≤1) ∧
      (∀a,2≤a → a≤k → Free H ((r-t)*a+t) a) ∧ (1-ε)*(n.choose t:ℝ)≤H.card*(r.choose t:ℝ) := by
  filter_upwards [reserved_coverage (oneEdge r t) pos sup] with n ⟨M,valid,clean,covers⟩
  have unif := combined_uniform (oneEdge r t).uniformE M
  have girth := oneEdge_high_girth valid clean
  refine ⟨_,unif,?_,girth,?_⟩
  · intro x size
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨em,es⟩ := mem_filter.mp he
    obtain ⟨fm,fs⟩ := mem_filter.mp hf
    by_contra ne
    have small := girth 2 (by decide) hk {e,f} (insert_subset em (singleton_subset_iff.mpr fm)) (by simp [ne])
    have over := card_le_card (subset_inter es fs)
    have eq := card_union_add_card_inter e f
    rw [unif e em,unif f fm] at eq
    have support : vertices {e,f}=e∪f := by ext v; simp [vertices]
    rw [support] at small
    omega
  ·
    rw [combined_edges (oneEdge r t) tr M valid,combined_reserved (oneEdge r t) M valid] at *
    simpa [oneEdge] using covers

end
end BrownErdosSos.Packing
