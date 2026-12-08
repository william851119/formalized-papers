import EntropyTuran.SpectralSpecial
import EntropyTuran.SpectralAdjacency

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)} {k : ℕ}

/-- A probability vector assigns total mass at most one to the ordered tuples
that are edges. This supplies the boundedness in the family supremum. -/
theorem radius_one_le_one (A : Finset (Finset V)) (k : ℕ) : radius A k 1≤1 := by
  unfold radius
  apply csSup_le (show (insert 0 {y | ∃x : V→ℝ,Normalized 1 x ∧ polynomial A k x=y}).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact zero_le_one
  · let f (v : Fin k→V) := ∏j,x (v j)
    have nn (s) : 0≤f s := prod_nonneg (fun j _=>hx.1 _)
    have sumx : ∑v,x v=1 := by simpa only [rpow_one] using hx.2
    calc
      _ = ∑v∈univ.image (Ordered.tuple (F:=A) (t:=k)),f v :=
        (sum_image (fun _ _ _ _ eq=>Ordered.tuple_distinguishes eq)).symm
      _ ≤ ∑v,f v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _=>nn v)
      _ = ∏ _j : Fin k,∑v,x v := (Fintype.prod_sum (fun _ v=>x v)).symm
      _ = 1 := by simp only [sumx,prod_const_one]

theorem scores_le_iff {p : ℝ} (hp : 0<p) (i : Fin k) {c : ℝ} (hc : 0≤c) :
    (∀P : Law (Edge A k),Symmetric P → exp (logScore p i P)≤c) ↔ radius A k p≤c := by
  cases isEmpty_or_nonempty (Edge A k) with
  | inl empty =>
    have z : IsGreatest (insert 0 {y | ∃x : V→ℝ, Normalized p x ∧ polynomial A k x=y}) 0 := by
      refine ⟨Or.inl rfl,?_⟩; rintro _ (rfl|⟨x,_,rfl⟩) <;> simp [polynomial]
    constructor
    · exact fun _=>z.csSup_eq.trans_le hc
    · intro _ P _
      obtain ⟨s,_⟩ := support_nonempty P
      exact isEmptyElim s
  | inr ne =>
    obtain ⟨Q,hQ,best⟩ := exists_maximizer (A:=A) hp i
    rw [proposition5_4 A hp i] at best
    exact ⟨fun cap=>best.symm.trans_le (cap Q hQ.1),fun cap P symm=>
      (exp_le_exp.mpr (hQ.2 P symm)).trans (best.trans_le cap)⟩

/-- Radius values and entropic scores over all allowed finite hosts. -/
def radiusValues (k : ℕ) (allow : (n : ℕ)→Finset (Finset (Fin n))→Prop) : Set ℝ :=
  insert 0 {y | ∃n,∃A : Finset (Finset (Fin n)),allow n A ∧ radius A k 1=y}

def scoreValues {k : ℕ} (i : Fin k) (allow : (n : ℕ)→Finset (Finset (Fin n))→Prop) : Set ℝ :=
  insert 0 {y | ∃n,∃A : Finset (Finset (Fin n)),allow n A ∧
    ∃P : Law (Edge A k),Symmetric P ∧ exp (logScore 1 i P)=y}

/-- Corollary 5.6 after the homomorphism-free characterization in Theorem 1.5.
The equality of the two suprema works for every class of finite hosts. -/
theorem family_supremum (i : Fin k) (allow : (n : ℕ)→Finset (Finset (Fin n))→Prop) :
    sSup (radiusValues k allow) = sSup (scoreValues i allow) := by
  have upperBoundsEq (c : ℝ) :
      c∈upperBounds (radiusValues k allow) ↔ c∈upperBounds (scoreValues i allow) := by
    constructor
    · intro h y hy
      have nn := h (show 0∈radiusValues k allow from Or.inl rfl)
      rcases hy with rfl|⟨n,A,ha,P,sy,rfl⟩
      · exact nn
      · exact (scores_le_iff zero_lt_one i nn).mpr (h (Or.inr ⟨n,A,ha,rfl⟩)) P sy
    · intro h y hy
      have nn := h (show 0∈scoreValues i allow from Or.inl rfl)
      rcases hy with rfl|⟨n,A,ha,rfl⟩
      · exact nn
      · exact (scores_le_iff zero_lt_one i nn).mp (fun P symm=>h (Or.inr ⟨n,A,ha,P,symm,rfl⟩))
  have bound : (1:ℝ)∈upperBounds (radiusValues k allow) := by
    rintro _ (rfl|⟨n,A,ha,rfl⟩)
    · exact zero_le_one
    · exact radius_one_le_one A k
  have r := isLUB_csSup (show (radiusValues k allow).Nonempty from ⟨0,Or.inl rfl⟩) ⟨1,bound⟩
  have s := isLUB_csSup (show (scoreValues i allow).Nonempty from ⟨0,Or.inl rfl⟩) ⟨1,(upperBoundsEq 1).mp bound⟩
  exact le_antisymm (r.2 ((upperBoundsEq _).mpr s.1)) (s.2 ((upperBoundsEq _).mp r.1))

theorem corollary5_6 (i : Fin k) (allow : (n : ℕ)→Finset (Finset (Fin n))→Prop) {turanDensity : ℝ}
    (density : turanDensity=sSup (radiusValues k allow)) : turanDensity=sSup (scoreValues i allow) :=
  density.trans (family_supremum i allow)

omit [Fintype V] [DecidableEq V] in
theorem cliqueFree_iff_no_hom (G : SimpleGraph V) (m : ℕ) :
    G.CliqueFree m ↔ ¬ Nonempty ((⊤ : SimpleGraph (Fin m)) →g G) := by
  constructor
  · rintro free ⟨f⟩
    exact (G.not_cliqueFree_iff_top_isContained m).mpr ⟨f.toCopy f.injective_of_top_hom⟩ free
  · intro no
    by_contra absent
    exact no ⟨(SimpleGraph.topEmbeddingOfNotCliqueFree absent).toHom⟩

/-- Corollary 5.7. On complete-graph-free hosts, the statement about all
symmetric edge laws and the statement about the blowup density are equivalent. -/
theorem corollary5_7 (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 0<r) :
    (G.CliqueFree (r+1) → ∀P : Law (Edge (G.cliqueFinset 2) 2),Symmetric P →
      exp (logScore 1 0 P)≤1-1/(r:ℝ)) ↔
    ((¬Nonempty ((⊤ : SimpleGraph (Fin (r+1))) →g G)) → radius (G.cliqueFinset 2) 2 1≤1-1/(r:ℝ)) := by
  rw [cliqueFree_iff_no_hom]
  have nn : 0≤1-1/(r:ℝ) := sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast hr))
  exact forall_congr' (fun _=>scores_le_iff zero_lt_one (0 : Fin 2) nn)

end
end EntropyTuran.Spectral
