import HypergraphJoints.LeadingOnFlat
import KKEntropy.FlatCountsDetection

namespace HypergraphJoints.Pattern.Configuration
open PolynomialMethod KKEntropy.Questions.FlatCounts.Jets KKEntropy.Joints Kakeya MvPolynomial Finset Module
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r} {L : Fin r→Type*}
    (C : Configuration K H P L) (T : P→H.Tuple L) (forms : ∀p,H.Forms L C.flat (C.point p) (T p))

def witnessChart (p : P) := (forms p).choose

def edgeSite (p : P) (e : H.Edge) : C.sites e.1 (T p e) :=
  ⟨p,mem_filter.mpr ⟨mem_univ _,Forms.contains _ _ (forms p) e⟩⟩

def keptOnFlat (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (e : H.Edge) :=
  lexKept (C.localCoordinates (T:=T p) (C.witnessChart T forms p) e)
    (fun q=>tag q.val) (fun q=>a q.val) (C.edgeSite T forms p e) n

theorem keptOnFlat_card (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (e : H.Edge) :
    (C.keptOnFlat T forms tag a n p e).card=C.rankCount tag a n p e.1 (T p e) :=
  C.local_rank _ (forms p).choose_spec.2 tag a n e (C.edgeSite T forms p e)

def surviving (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) : Finset (Exponent d) :=
  (boundedExponents d n).filter fun g=>∀e,H.alongPart e g∈C.keptOnFlat T forms tag a n p e

theorem detects [Nonempty P] (tag : P→ℕ) (a : P→ℤ) (n : ℕ)
    (f : Poly (Fin d) K) (bound : f.totalDegree≤n) (nz : f≠0) :
    ∃p,∃ g∈C.surviving T forms tag a n p,coeff g (pull (C.witnessChart T forms p) f)≠0 := by
  obtain ⟨p,t,tn,found,prior⟩ := earliest C.point tag a f bound nz
  let A := C.witnessChart T forms p
  have origin : A 0=C.point p := (forms p).choose_spec.1
  have low : Vanishes t 0 (pull A f) :=
    (vanishes_pull A 0 t f).mpr (by simpa only [origin,before_self] using prior p)
  have high : ¬Vanishes (t+1) 0 (pull A f) := fun h=>found (origin ▸ (vanishes_pull ..).mp h)
  unfold Vanishes at high
  push Not at high
  obtain ⟨b,bt,bnz⟩ := high
  have bt' : b.degree=t := by have small : ¬b.degree<t := fun h=>bnz (low _ h); omega
  rw [eval_hasse,shift_zero] at bnz
  let S := (boundedExponents d n).filter (fun g=>g.degree=t ∧ coeff g (pull A f)≠0)
  have mem (g : Exponent d) : g∈S ↔ g.degree=t ∧ coeff g (pull A f)≠0 := by
    rw [mem_filter,mem_boundedExponents]
    exact ⟨And.right,fun h=>⟨h.1.trans_le tn,h⟩⟩
  obtain ⟨g,hg,greatest⟩ := exists_max_image S toLex ⟨b,(mem b).mpr ⟨bt',bnz⟩⟩
  obtain ⟨gt,detected⟩ := (mem g).mp hg
  have larger (g' : Exponent d) (dg : g'.degree=g.degree) (bigger : toLex g<toLex g') :
      coeff g' (pull A f)=0 := by
    by_contra nonzero
    exact bigger.not_ge (greatest _ ((mem g').mpr ⟨dg.trans gt,nonzero⟩))
  refine ⟨p,g,mem_filter.mpr ⟨mem_boundedExponents.mpr (gt.trans_le tn),?_⟩,detected⟩
  intro e
  apply C.leading_on_flat A origin (forms p).choose_spec.2 tag a n f bound g (gt.trans_le tn)
    _ detected larger e (C.edgeSite T forms p e) rfl
  exact gt ▸ prior

/-- The ambient Taylor coefficient functionals from the intersection of
all projected selections detect every nonzero polynomial of degree ≤n. -/
theorem lemma4_8 [Nonempty P] (tag : P→ℕ) (a : P→ℤ) (n : ℕ) :
    (n+d).choose d ≤ ∑p,(C.surviving T forms tag a n p).card := by
  let I := (p : P) × ↥(C.surviving T forms tag a n p)
  let test : KKEntropy.Questions.FlatCounts.Jets.Space K d n →ₗ[K] (I→K) :=
    LinearMap.pi fun z=>
      (((lcoeff K z.2.val).comp (pull (C.witnessChart T forms z.1)).toLinearMap).comp
      (restrictSupport K (boundedExponents d n : Set (Exponent d))).subtype)
  have inj : Function.Injective test := (injective_iff_map_eq_zero _).mpr fun f zero=> by
    by_contra nz
    obtain ⟨p,g,mem,found⟩ := C.detects T forms tag a n f.val (degree f) (fun eq=>nz (Subtype.ext eq))
    exact found (congrFun zero (⟨p,⟨g,mem⟩⟩ : I))
  calc
    (n+d).choose d = finrank K (KKEntropy.Questions.FlatCounts.Jets.Space K d n) := dimension.symm
    _ ≤ finrank K (I→K) := LinearMap.finrank_le_finrank_of_injective inj
    _ = _ := by simp [I,finrank_fintype_fun_eq_card,Fintype.card_sigma]

end
end HypergraphJoints.Pattern.Configuration
