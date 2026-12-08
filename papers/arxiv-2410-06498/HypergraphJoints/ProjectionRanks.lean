import HypergraphJoints.LexVanishing

namespace HypergraphJoints.Pattern.Configuration
open PolynomialMethod KKEntropy.Questions.FlatCounts.Jets Kakeya Finset
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r} {L : Fin r→Type*}
    (C : Configuration K H P L) (T : P→H.Tuple L) (forms : ∀p,H.Forms L C.flat (C.point p) (T p))

private def boundedVector {k : ℕ} (n : ℕ) (b : Exponent k) (i : Fin k) :=
  Fin.ofNat (n+1) (b i)

private theorem vector_inj {k n : ℕ} {S : Finset (Exponent k)} (bound : ∀ b∈S,b.degree≤n) :
    Set.InjOn (boundedVector (k:=k) n) (S : Set (Exponent k)) := by
  intro x hx y hy eq
  ext i
  have bx := (Finsupp.le_degree i x).trans (bound x hx)
  have by' := (Finsupp.le_degree i y).trans (bound y hy)
  simpa only [boundedVector,Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_of_le bx),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le by')] using congrArg Fin.val (congrFun eq i)

include forms in
/-- The projected grid families needed to combine Lemmas 4.7 and 4.8.
Their local sizes are exactly the intrinsic rank counts, and each
ambient exponent projects into every accepted local family. -/
theorem projection_ranks [Nonempty P] (tag : P→ℕ) (a : P→ℤ) (n : ℕ) :
    ∃ (G : P→Finset (Fin d→Fin (n+1))) (D : P→(e : H.Edge)→Finset (↥(H.mask (.inl e))→Fin (n+1))),
      (n+d).choose d≤∑p,(G p).card ∧
      (∀p e,(D p e).card=C.rankCount tag a n p e.1 (T p e)) ∧
      ∀p,∀z∈G p,∀e,(fun j : H.mask (.inl e)=>z j.val)∈D p e := by
  classical
  let B := C.surviving T forms tag a n
  let A := C.keptOnFlat T forms tag a n
  let vec (e : H.Edge) (b : Exponent (H.dim e.1)) (j : H.mask (.inl e)) :=
    boundedVector n b ((H.alongOrder e).symm j)
  let G (p : P) := (B p).image (boundedVector n)
  let D (p : P) (e : H.Edge) := (A p e).image (vec e)
  have bg (p : P) : (G p).card=(B p).card := card_image_of_injOn
    (vector_inj (fun _ h=>mem_boundedExponents.mp (mem_filter.mp h).1))
  have small (p : P) (e : H.Edge) (b : Exponent (H.dim e.1)) (hb : b∈A p e) : b.degree≤n := by
    obtain ⟨t,ht,hl⟩ := mem_biUnion.mp hb
    have deg := lexLayer_degree _ _ _ _ hl
    rw [before_self] at deg
    exact deg.trans_le (Nat.le_of_lt_succ (mem_range.mp ht))
  have bd (p : P) (e : H.Edge) : (D p e).card=(A p e).card := by
    apply card_image_of_injOn
    intro b hb c hc eq
    apply vector_inj (small p e) hb hc
    funext j
    simpa [vec] using congrFun eq ((H.alongOrder e) j)
  refine ⟨G,D,?_,fun p e=>(bd p e).trans (C.keptOnFlat_card T forms tag a n p e),?_⟩
  · simpa only [bg] using C.lemma4_8 T forms tag a n
  · intro p z hz e
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨H.alongPart e g,(mem_filter.mp hg).2 e,?_⟩
    funext j
    simp [vec,boundedVector,alongPart]

end
end HypergraphJoints.Pattern.Configuration
