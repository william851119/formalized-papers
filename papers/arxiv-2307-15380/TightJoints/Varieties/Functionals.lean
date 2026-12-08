import TightJoints.Varieties.Separator
import TightJoints.Curves.PrincipalSymbol

namespace TightJoints.Varieties
open Curves Module MvPolynomial Finset
noncomputable section
variable {K P : Type*} [Field K] {d : ℕ}

def centeredMonomial (p : Point d K) (b : Fin d→₀ℕ) : Ambient d K :=
  (Kakeya.shift p).symm (monomial b 1)

theorem centered_vanishes (p : Point d K) (b : Fin d→₀ℕ) :
    Kakeya.Vanishes b.degree p (centeredMonomial p b : Ambient d K) := by
  classical
  intro c hc
  rw [Kakeya.eval_hasse]
  simp [centeredMonomial,coeff_monomial,show b≠c from fun h => by subst c; omega]

theorem taylor_centered (p : Point d K) (f : Ambient d K) :
    f = ∑ b∈(Kakeya.shift p f).support, eval p (Kakeya.hasse b f) • centeredMonomial p b := by
  apply (Kakeya.shift p).injective
  rw [map_sum]
  conv_lhs => rw [(Kakeya.shift p f).as_sum]
  apply sum_congr rfl
  intro b _
  simp [centeredMonomial,Kakeya.eval_hasse,smul_monomial]

/-- The constant-coefficient operator realizing an arbitrary linear
functional on the intrinsic r-jet at p. -/
def Variety.functionalOperator (V : Variety K d) (p : Point d K) (hp : V.On p) (r : ℕ)
    (φ : (V.Ring ⧸ (V.pointIdeal p hp)^(r+1)) →ₗ[K] K) : End K (Ambient d K) :=
  ∑ b∈Kakeya.boundedExponents d r,
    φ (Ideal.Quotient.mk _ (V.restrict (centeredMonomial p b))) • Kakeya.hasse b

theorem Variety.functional_order (V : Variety K d) (p : Point d K) (hp : V.On p) (r : ℕ) (φ) :
    V.functionalOperator p hp r φ ∈ operators d K r :=
  (operators ..).sum_mem fun _ hb => (operators ..).smul_mem _ (hasse_mem (Kakeya.mem_boundedExponents.mp hb))

theorem Variety.functional_eval (V : Variety K d) (p : Point d K) (hp : V.On p) (r : ℕ) (φ)
    (f : Ambient d K) : eval p (V.functionalOperator p hp r φ f) = φ (Ideal.Quotient.mk _ (V.restrict f)) := by
  classical
  let τ := (Ideal.Quotient.mkₐ K ((V.pointIdeal p hp)^(r+1))).comp V.restrict
  let w (b) := φ (τ (centeredMonomial p b))
  let u (b) := w b * eval p (Kakeya.hasse b f)
  let A := Kakeya.boundedExponents d r
  let S := (Kakeya.shift p f).support
  have eq : ∑ b∈A,u b = ∑ b∈S,u b := by
    calc
      _ = ∑ b∈A∪S,u b := sum_subset subset_union_left fun b _ hb => by
        have high : r<b.degree := by simpa [A] using hb
        have h := V.restrict_mem_power p hp (centered_vanishes p b)
        have zero : τ (centeredMonomial p b)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.pow_le_pow_right high) h)
        simp [u,w,zero]
      _ = _ := (sum_subset subset_union_right fun b _ hb => by
        simp [u,Kakeya.eval_hasse,notMem_support_iff.mp hb]).symm
  simp only [Variety.functionalOperator,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,smul_eval]
  change ∑ b∈A,u b = φ (τ f)
  rw [eq]
  have h := congrArg (fun g => φ (τ g)) (taylor_centered p f)
  simpa only [u,w,S,map_sum,map_smul,smul_eq_mul,mul_comm] using h.symm

namespace Sites
variable [DecidableEq P] {V : Variety K d} (X : Sites V P)

/-- Exactly the layer rank many ambient differential operators suffice
to separate its image, even though its truncated coordinate ring has
additional unrelated functionals. -/
theorem select_layer (v : P→ℕ) (p : P) (n : ℕ) :
    ∃ D : Fin (X.increment n v p) → End K (Ambient d K),
      (∀j,D j∈operators d K (v p)) ∧
      ∀ (f : Ambient d K) (hf : V.restrict f∈V.space n),
        (⟨V.restrict f,hf⟩ : V.space n)∈X.residual v n →
        (∀ j,eval (X.point p) (D j f)=0) → V.restrict f∈X.ideal p^(v p+1) := by
  classical
  let L := X.layer v p n
  let U := LinearMap.range L
  let b := Module.finBasisOfFinrankEq K U (X.layer_rank v p n)
  choose φ hφ using fun j => (b.coord j).exists_extend
  refine ⟨fun j => V.functionalOperator (X.point p) (X.onVariety p) _ (φ j),
    fun j => V.functional_order (X.point p) (X.onVariety p) (v p) (φ j),?_⟩
  intro f hf hr hz
  let g : X.residual v n := ⟨⟨V.restrict f,hf⟩,hr⟩
  have zero : (⟨L g,LinearMap.mem_range_self L g⟩ : U)=0 := by
    apply b.repr.injective
    ext j
    have h := hz j
    rw [V.functional_eval] at h
    have restrict := LinearMap.congr_fun (hφ j) (⟨L g,LinearMap.mem_range_self L g⟩ : U)
    rw [map_zero,Finsupp.zero_apply]
    change b.coord j _=0
    exact restrict.symm.trans h
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val zero)

end Sites
end
end TightJoints.Varieties
