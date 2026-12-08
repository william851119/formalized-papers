import HypergraphJoints.LexPivots
import KKEntropy.FlatCountsPriority

namespace HypergraphJoints.PolynomialMethod
open KKEntropy.Questions.FlatCounts.Jets Kakeya MvPolynomial Finset Module
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] [DecidableEq P] {k : ℕ}

private abbrev lexOrder (k t : ℕ) : LinearOrder (↥(boundedExponents k t)) :=
  LinearOrder.lift' (fun a : ↥(boundedExponents k t)=>toLex a.val)
    (toLex.injective.comp Subtype.val_injective)

def lexLayer (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) :=
  letI := lexOrder k (v p)
  (pivots (layer x v p n).range).image Subtype.val

theorem lexLayer_card (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) :
    (lexLayer x v p n).card=increment x n v p := by
  letI := lexOrder k (v p)
  rw [lexLayer,card_image_of_injective _ Subtype.val_injective,card_pivots,layer_rank]

omit [DecidableEq P] in
theorem lexLayer_degree (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) {b : Exponent k}
    (chosen : b∈lexLayer x v p n) : b.degree=v p := by
  letI := lexOrder k (v p)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp chosen
  apply le_antisymm (mem_boundedExponents.mp i.prop)
  by_contra! lt
  obtain ⟨y,hy,_⟩ := (mem_pivots _ i).mp hi
  obtain ⟨f,hf⟩ := y.property
  exact hy (by rw [←hf,layer_at]; exact f.prop p i.val lt)

omit [DecidableEq P] in
/-- If an order-r functional detects a polynomial annihilated by the
previous visits, and every larger lexicographic index of order r vanishes,
the decreasing lexicographic row scan must keep the detecting functional. -/
theorem lexLayer_leading (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ)
    (f : Space K k n) (prior : ∀q,Vanishes (v q) (x q) f.val) (b : Exponent k)
    (size : b.degree=v p) (detected : eval (x p) (hasse b f.val)≠0)
    (larger : ∀ c : Exponent k,c.degree=v p → toLex b<toLex c → eval (x p) (hasse c f.val)=0) :
    b∈lexLayer x v p n := by
  letI := lexOrder k (v p)
  let i : boundedExponents k (v p) := ⟨b,mem_boundedExponents.mpr size.le⟩
  refine mem_image.mpr ⟨i,(mem_pivots _ i).mpr ?_,rfl⟩
  let g : residual x v n := ⟨f,prior⟩
  let y : (layer x v p n).range := ⟨layer x v p n g,⟨g,rfl⟩⟩
  refine ⟨y,?_,?_⟩
  · simpa only [y,layer_at,i,g] using detected
  · intro j above
    change layer x v p n g j=0
    rw [layer_at]
    rcases (mem_boundedExponents.mp j.prop).eq_or_lt with same|lt
    · exact larger j.val same above
    · exact prior p _ lt

def lexKept (x : P→Fin k→K) (tag : P→ℕ) (a : P→ℤ) (p : P) (n : ℕ) :=
  (range (n+1)).biUnion fun t=>lexLayer x (before tag a p t) p n

theorem lexKept_card (x : P→Fin k→K) (tag : P→ℕ) (a : P→ℤ) (p : P) (n : ℕ) :
    (lexKept x tag a p n).card=assigned x tag a n p := by
  rw [lexKept,card_biUnion]
  · simp only [lexLayer_card,assigned]
  · intro t _ s _ ne
    apply disjoint_left.mpr
    intro b h₁ h₂
    have d₁ := lexLayer_degree _ _ _ _ h₁
    have d₂ := lexLayer_degree _ _ _ _ h₂
    rw [before_self] at d₁ d₂
    exact ne (d₁.symm.trans d₂)

end
end HypergraphJoints.PolynomialMethod
