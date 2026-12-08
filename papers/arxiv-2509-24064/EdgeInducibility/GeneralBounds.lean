import EdgeInducibility.FractionalBlowup
import EdgeInducibility.OrdinaryCopies

namespace EdgeInducibility
open Finset SimpleGraph Real Filter
open scoped Classical Topology
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)

def ordinaryExtremum (m : ℕ) : ℕ :=
  sSup {k | ∃ n,∃ H : SimpleGraph (Fin n),H.edgeFinset.card=m ∧ H.copyCount G=k}

private theorem ordinary_bdd (noIsolates : ∀ v,∃ u,G.Adj v u) (m : ℕ) :
    BddAbove {k | ∃ n,∃ H : SimpleGraph (Fin n),H.edgeFinset.card=m ∧ H.copyCount G=k} := by
  refine ⟨⌈(2*(m:ℝ))^(fractionalNumber G)/(aut G:ℝ)⌉₊,?_⟩
  rintro _ ⟨n,H,rfl,rfl⟩
  exact Nat.cast_le.mp ((ordinary_upper G H noIsolates).trans (Nat.le_ceil _))

theorem edgeExtremum_le_ordinary (noIsolates : ∀ v,∃ u,G.Adj v u) (m : ℕ) :
    edgeExtremum G m≤ordinaryExtremum G m := by
  obtain ⟨n,H,hm,eq⟩ := edgeExtremum_attained G noIsolates m
  rw [←eq]
  exact (induced_le_ordinary G H).trans (le_csSup (ordinary_bdd G noIsolates m) ⟨n,H,hm,rfl⟩)

theorem theorem1_1_upper (noIsolates : ∀ v,∃ u,G.Adj v u) (m : ℕ) :
    (ordinaryExtremum G m:ℝ)≤(2*(m:ℝ))^(fractionalNumber G)/(aut G:ℝ) := by
  obtain ⟨n,H,hm,_⟩ := edgeExtremum_attained G noIsolates m
  let S : Set ℕ := {k | ∃ n,∃ H : SimpleGraph (Fin n),H.edgeFinset.card=m ∧ H.copyCount G=k}
  have nonempty : S.Nonempty := ⟨_,n,H,hm,rfl⟩
  obtain ⟨_,K,hK,eq⟩ := Nat.sSup_mem nonempty (ordinary_bdd G noIsolates m)
  change K.copyCount G=ordinaryExtremum G m at eq
  simpa only [hK,eq] using ordinary_upper G K noIsolates

theorem lemma2_8_upper (noIsolates : ∀ v,∃ u,G.Adj v u) (m : ℕ) :
    (edgeExtremum G m:ℝ)≤(2*(m:ℝ))^(fractionalNumber G)/(aut G:ℝ) :=
  (Nat.cast_le.mpr (edgeExtremum_le_ordinary G noIsolates m)).trans (theorem1_1_upper G noIsolates m)

private theorem noVertices (noIsolates : ∀ v,∃ u,G.Adj v u) (zero : G.edgeFinset.card=0) : IsEmpty V := by
  constructor
  intro v
  obtain ⟨u,adj⟩ := noIsolates v
  have mem : s(v,u)∈G.edgeFinset := G.mem_edgeFinset.mpr adj
  rw [card_eq_zero.mp zero] at mem
  exact notMem_empty _ mem

private theorem empty_pattern [IsEmpty V] (H : SimpleGraph W) :
    copies G H=1 ∧ fractionalNumber G=0 ∧ aut G=1 := by
  letI : Unique (G ≃g G) :=
    ⟨⟨RelIso.refl _⟩,fun f => RelIso.ext (fun v => isEmptyElim v)⟩
  letI : Unique (G ↪g H) :=
    ⟨⟨⟨⟨isEmptyElim,fun v => isEmptyElim v⟩,fun {v} => isEmptyElim v⟩⟩,
      fun f => RelEmbedding.ext fun v => isEmptyElim v⟩
  obtain ⟨x,_,eq⟩ := fractional_attained G
  have one : aut G=1 := Fintype.card_unique
  have h := labelled_eq G H
  rw [one,mul_one] at h
  exact ⟨h.symm.trans Fintype.card_unique,by simpa using eq.symm,one⟩

/-- The finite upper bound and asymptotic lower bound for induced copies. -/
theorem lemma2_8 (noIsolates : ∀ v,∃ u,G.Adj v u) :
    (∀ m:ℕ, (edgeExtremum G m:ℝ)≤(2*(m:ℝ))^(fractionalNumber G)/(aut G:ℝ)) ∧
    ∀ ε:ℝ,0<ε → ∀ᶠ m : ℕ in atTop,
      (1-ε)*((m:ℝ)/G.edgeFinset.card)^(fractionalNumber G) ≤ (edgeExtremum G m:ℝ) := by
  refine ⟨lemma2_8_upper G noIsolates,?_⟩
  intro ε pos
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with zero|e
  · letI := noVertices G noIsolates zero
    apply Eventually.of_forall
    intro m
    obtain ⟨_,H,_,eq⟩ := edgeExtremum_attained G noIsolates m
    obtain ⟨one,frac,_⟩ := empty_pattern G H
    rw [←eq,one,frac,rpow_zero,mul_one,Nat.cast_one]
    linarith
  · exact lemma2_8_lower G noIsolates e pos

/-- Alon and Friedgut–Kahn's ordinary subgraph bounds used in the proof of Lemma 2.8. -/
theorem theorem1_1 (noIsolates : ∀ v,∃ u,G.Adj v u) :
    (∀ m:ℕ, (ordinaryExtremum G m:ℝ)≤(2*(m:ℝ))^(fractionalNumber G)/(aut G:ℝ)) ∧
    ∀ ε:ℝ,0<ε → ∀ᶠ m : ℕ in atTop,
      (1-ε)*((m:ℝ)/G.edgeFinset.card)^(fractionalNumber G) ≤ (ordinaryExtremum G m:ℝ) := by
  refine ⟨theorem1_1_upper G noIsolates,?_⟩
  intro ε pos
  filter_upwards [(lemma2_8 G noIsolates).2 ε pos] with m hm
  exact hm.trans (Nat.cast_le.mpr (edgeExtremum_le_ordinary G noIsolates m))

/-- Corollary 2.9. Normalize the two bounds by the number of automorphisms
and the fractional power of the number of oriented host edges. -/
theorem corollary2_9 (noIsolates : ∀ v,∃ u,G.Adj v u) :
    (aut G:ℝ)/(2*(G.edgeFinset.card:ℝ))^(fractionalNumber G) ≤ edgeInducibility G ∧
    edgeInducibility G≤1 := by
  let p := fractionalNumber G
  let A : ℝ := aut G
  let B := (2*(G.edgeFinset.card:ℝ))^p
  let D (m : ℕ) := (2*(m:ℝ))^p
  let F (m : ℕ) := A*edgeExtremum G m/D m
  have a : 0<A := Nat.cast_pos.mpr (aut_pos G)
  have b : 0<B := by
    rcases Nat.eq_zero_or_pos G.edgeFinset.card with zero|he
    · letI := noVertices G noIsolates zero
      simp [B,p,(empty_pattern G G).2.1]
    · apply rpow_pos_of_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr he))
  have d {m : ℕ} (hm : 0<m) : 0<D m :=
    rpow_pos_of_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hm)) _
  have upper : ∀ᶠ m in atTop,F m≤1 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hi : (edgeExtremum G m:ℝ)≤D m/A := lemma2_8_upper G noIsolates m
    exact (div_le_one (d hm)).mpr (by simpa only [mul_comm] using (le_div_iff₀ a).mp hi)
  change A/B≤limsup F atTop ∧ limsup F atTop≤1
  refine ⟨?_,limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall (fun m => show 0≤F m by dsimp [F,D,A]; positivity))) upper⟩
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le upper)
  intro c hc
  by_contra! small
  let ε := (A/B-c)/(2*(A/B))
  have ep : 0<ε := div_pos (sub_pos.mpr small) (mul_pos (by norm_num) (div_pos a b))
  obtain ⟨m,lower,cap,hm⟩ := (((lemma2_8 G noIsolates).2 ε ep).and
    (hc.and (eventually_ge_atTop (1:ℕ)))).exists
  have ratio : ((m:ℝ)/G.edgeFinset.card)^p=D m/B := by
    dsimp [D,B]
    rw [←div_rpow (by positivity) (by positivity)]
    congr 1
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
  change (1-ε)*((m:ℝ)/G.edgeFinset.card)^p≤_ at lower
  rw [ratio] at lower
  have fixed : (1-ε)*(A/B)≤F m := by
    apply (le_div_iff₀ (d hm)).mpr
    calc
      _ = A*((1-ε)*(D m/B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower a.le
  have eq : (1-ε)*(A/B)=(A/B+c)/2 := by
    dsimp [ε]; field_simp; ring
  rw [eq] at fixed
  linarith

end
end EdgeInducibility
