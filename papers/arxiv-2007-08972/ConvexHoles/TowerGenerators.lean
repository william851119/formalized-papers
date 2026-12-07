import ConvexHoles.TowerPlace

namespace ConvexHoles.Tower
noncomputable section

structure Generators {K : Type} [Field K] {k : ℕ} {x : K} (E : SplitEvaluations k x) where
  first : K
  rootsAt : Fin k → K
  first_series (b : Branch k) : E.atBranch b first =
    algebraMap Series (FractionRing Series) (PowerSeries.C (b.1:Constants)+PowerSeries.X)
  root_value (b : Branch k) (i : Fin k) : HasValue (E.atBranch b) (rootsAt i) (b.2 i:Constants)

def baseGenerators : Generators firstEvaluations where
  first := RatFunc.X
  rootsAt := Fin.elim0
  first_series b := rationalAt_X _
  root_value _ i := Fin.elim0 i

theorem HasValue.extend {K : Type} [Field K] {k : ℕ} {x : K} {E : SplitEvaluations k x}
    [Fact (Irreducible (stepPolynomial x))] {b : Branch (k+1)} {a : K} {c : Constants}
    (value : HasValue (E.atBranch (restrict b (Nat.le_succ k))) a c) :
    HasValue ((extendEvaluations E).atBranch b) (AdjoinRoot.of _ a) c := by
  simpa only [HasValue,extendEvaluations_base] using value

def Generators.next {K : Type} [Field K] {k : ℕ} {x : K} {E : SplitEvaluations k x}
    (G : Generators E) [Fact (Irreducible (stepPolynomial x))] : Generators (extendEvaluations E) where
  first := AdjoinRoot.of _ G.first
  rootsAt := Fin.lastCases (AdjoinRoot.root _) (fun i => AdjoinRoot.of _ (G.rootsAt i))
  first_series b := (extendEvaluations_base E b G.first).trans (G.first_series _)
  root_value b := Fin.lastCases
    (by simpa using (show HasValue ((extendEvaluations E).atBranch b) (AdjoinRoot.root _) (b.2 (Fin.last k)) from
        ⟨_,extendEvaluations_root E b,liftRoot_zero ..⟩))
    (fun i => by
      have h : Fin.castLE (Nat.le_succ k) i=i.castSucc := Fin.ext rfl
      simpa [restrict,h] using (G.root_value (restrict b (Nat.le_succ k)) i).extend)

theorem Generators.first_value {K : Type} [Field K] {k : ℕ} {x : K}
    {E : SplitEvaluations k x} (G : Generators E) (b : Branch k) :
    HasValue (E.atBranch b) G.first (b.1:Constants) := ⟨_,G.first_series b,by simp⟩

/-- A root of Z²+Z+1 generates all four residue values by 0, 1, z, z². -/
theorem four_values (z : ↥roots) (c : Constants) :
    c=0 ∨ c=1 ∨ c=(z:Constants) ∨ c=(z:Constants)^2 := by
  classical
  by_cases zero : c=0
  · exact Or.inl zero
  by_cases one : c=1
  · exact Or.inr (Or.inl one)
  have mem := (roots_eq_pair z).le (mem_roots.mpr ⟨one,zero⟩)
  simpa [Finset.mem_insert,Finset.mem_singleton,zero,one] using mem

theorem residue_scalar {K : Type} [Field K] {f g : K →+* FractionRing Series}
    {z : ↥roots} {a : K} (hf : HasValue f a z) (hg : HasValue g a z) (c : Constants) :
    ∃ t : K, HasValue f t c ∧ HasValue g t c := by
  rcases four_values z c with rfl | rfl | rfl | rfl
  · exact ⟨0,.zero f,.zero g⟩
  · exact ⟨1,.one f,.one g⟩
  · exact ⟨a,hf,hg⟩
  · exact ⟨a*a,by simpa [pow_two] using hf.mul hf,by simpa [pow_two] using hg.mul hg⟩

theorem residue_field_at_root {K : Type} [Field K] {f : K →+* FractionRing Series}
    {z : ↥roots} {a : K} (hz : HasValue f a z) : Function.Surjective (residueEmbedding f) := by
  intro c
  obtain ⟨t,ht,_⟩ := residue_scalar hz hz c
  exact ⟨IsLocalRing.residue (place f) ⟨t,ht.mem⟩,ht.atZero_eq⟩

theorem equal_place_value {K : Type} [Field K] {f g : K →+* FractionRing Series}
    {z : ↥roots} {a : K} (hf : HasValue f a z) (hg : HasValue g a z)
    (same : place f=place g) {u : K} {v w : Constants} (fv : HasValue f u v)
    (gw : HasValue g u w) : v=w := by
  obtain ⟨t,ft,gt⟩ := residue_scalar hf hg v
  have atF := (fv.sub ft).mem_nonunits_iff.mpr (sub_self v)
  rw [same] at atF
  exact (sub_eq_zero.mp ((gw.sub gt).mem_nonunits_iff.mp atF)).symm

/-- The branches with a fixed first Artin–Schreier residue are distinct
places over F₂. Each has residue field F₄, hence degree two. -/
theorem Generators.quadratic_places {K : Type} [Field K] {k : ℕ} {x : K} {E : SplitEvaluations (k+1) x}
    (G : Generators E) (z : ↥roots) :
    Function.Injective (fun b : Branch k => place (E.atBranch (chooseFirst z b))) ∧
    ∀ b : Branch k, Nonempty (IsLocalRing.ResidueField (place (E.atBranch (chooseFirst z b))) ≃+* Constants) := by
  have first (b : Branch k) : HasValue (E.atBranch (chooseFirst z b)) (G.rootsAt 0) z := by
    simpa [chooseFirst] using G.root_value (chooseFirst z b) 0
  refine ⟨?_,fun b => ⟨RingEquiv.ofBijective _ ⟨(residueEmbedding _).injective,residue_field_at_root (first b)⟩⟩⟩
  intro b c eq
  apply Prod.ext
  · apply Units.ext
    exact equal_place_value (first b) (first c) eq (G.first_value _) (G.first_value _)
  · funext i
    apply Subtype.ext
    simpa [chooseFirst] using equal_place_value (first b) (first c) eq
      (G.root_value _ i.succ) (G.root_value _ i.succ)

end
end ConvexHoles.Tower
