import Oddtown.LowerTensor
import Mathlib.Data.Fin.Embedding

namespace Oddtown
open Finset Matrix
open scoped Classical
noncomputable section

theorem OddRows.le_maxSize {ℓ n : ℕ} [Nontrivial (ZMod ℓ)] {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J (ZMod ℓ)} (h : OddRows A) (le : Fintype.card J ≤ n) :
    Fintype.card I ≤ maxSize ℓ n := by
  classical
  obtain ⟨G,good,num⟩ := h.realize
  let e := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb le)
  let F := G.image (Finset.map e)
  have odd : IsOddtown ℓ F := by
    constructor
    · intro S hS; obtain ⟨T,hT,rfl⟩ := mem_image.mp hS; simpa using good.1 T hT
    · intro S hS T hT ne
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
      obtain ⟨V,hV,rfl⟩ := mem_image.mp hT
      rw [←map_inter,card_map]
      exact good.2 U hU V hV fun eq => ne (congrArg _ eq)
  exact (show F.card=Fintype.card I from (card_image_of_injective _ (map_injective e)).trans num) ▸
    (Oddtown.le_maxSize odd)

private abbrev Pair (I : Type*) [LT I] := {p : I×I // p.1<p.2}

/-- Number of correction columns per unit of mixed-block rank. -/
def correctionFactor (ℓ : ℕ) : ℕ :=
  Fintype.card (Pair ℓ.primeFactors) * ((2*ℓ-1)*(ℓ-1)^2)

private theorem mixedRank {ℓ m : ℕ} (pos : ℓ≠0)
    (M : ℓ.primeFactors → Matrix (Fin m) (Fin m) (ZMod ℓ)) {r : ℝ}
    (small : ∀ i t, t≠i → (innerRank ((M i).map (component pos t)):ℝ)≤r)
    (i j : ℓ.primeFactors) (ne : i≠j) (hr : 0≤r) :
    (innerRank (M i*(M j).transpose):ℝ)≤r := by
  rw [lemma2_7 pos, ←Nat.le_floor_iff hr]
  apply Finset.sup_le
  intro t _
  let f := component pos t
  have eq : (M i*(M j).transpose).map f = (M i).map f*((M j).map f).transpose :=
    Matrix.map_mul
  rw [eq]
  have rank := innerRank_mul ((M i).map f) (((M j).map f).transpose)
  rw [innerRank_transpose] at rank
  by_cases ti : t=i
  · exact rank.trans ((min_le_right ..).trans (Nat.le_floor (small j t (ti ▸ ne))))
  · exact rank.trans ((min_le_left ..).trans (Nat.le_floor (small i t ti)))

private def part {I J : Type*} [LinearOrder I] {n ℓ : ℕ}
    (p : Pair I) (U V : Matrix (Fin n) J (ZMod ℓ)) : Matrix (I × Fin n) J (ZMod ℓ) :=
  fun x k => if x.1=p.1.1 then U x.2 k else if x.1=p.1.2 then V x.2 k else 0

private theorem part_self {I J : Type*} [LinearOrder I] [Fintype J] {n ℓ : ℕ}
    (p : Pair I) (U V : Matrix (Fin n) J (ZMod ℓ)) (hu : U*U.transpose=0) (hv : V*V.transpose=0)
    (i : I) (x y : Fin n) :
    (part p U V*(part p U V).transpose) (i,x) (i,y)=0 := by
  by_cases a : i=p.1.1
  · simpa [Matrix.mul_apply,part,a] using congrArg (fun T : Matrix _ _ _ => T x y) hu
  by_cases b : i=p.1.2
  · simpa [Matrix.mul_apply,part,b,p.2.ne'] using congrArg (fun T : Matrix _ _ _ => T x y) hv
  simp [Matrix.mul_apply,part,a,b]

private theorem part_mixed {I J : Type*} [LinearOrder I] [Fintype J] {n ℓ : ℕ}
    (p : Pair I) (U V : Matrix (Fin n) J (ZMod ℓ)) {i j : I} (ij : i<j) (x y : Fin n) :
    (part p U V*(part p U V).transpose) (i,x) (j,y) =
      if p.val=(i,j) then (U*V.transpose) x y else 0 := by
  obtain ⟨⟨a,b⟩,ab⟩ := p
  by_cases ia : i=a <;> by_cases jb : j=b
  · subst a b; simp [Matrix.mul_apply,part,ij.ne']
  · have ja : j≠a := fun eq => ij.ne (ia.trans eq.symm)
    simp [Matrix.mul_apply,part,ia,jb,ja,Ne.symm jb]
  · have ib : i≠b := fun eq => ij.ne (eq.trans jb.symm)
    simp [Matrix.mul_apply,part,ia,ib,Ne.symm ia]
  · by_cases ib : i=b
    · have ja : j≠a := by intro eq; subst a b; exact (lt_asymm ij ab)
      simp [Matrix.mul_apply,part,ja,jb,Ne.symm ia]
    · simp [Matrix.mul_apply,part,ia,ib,Ne.symm ia]

/-- Equations (8)–(10). Simultaneously cancel the mixed Gram blocks by giving
each unordered pair its own correction columns. -/
theorem superimpose {ℓ m n : ℕ} [NeZero ℓ] [Nontrivial (ZMod ℓ)] (pos : ℓ≠0)
    (M : ℓ.primeFactors → Matrix (Fin m) (Fin m) (ZMod ℓ)) (good : ∀ i, OddRows (M i))
    {r : ℝ} (hr : 0≤r) (small : ∀ i t, t≠i → (innerRank ((M i).map (component pos t)):ℝ)≤r)
    (space : (m:ℝ)+(correctionFactor ℓ:ℝ)*r≤n) :
    ℓ.primeFactors.card*m≤maxSize ℓ n := by
  let I := ↥ℓ.primeFactors
  let P := Pair I
  let W (p : P) := M p.1.1 * (M p.1.2).transpose
  choose s size U V bu bv uu vv uv using fun p : P => lemma2_8 (W p)
  let T (p : P) := part p (U p) (V p)
  let J := Fin m ⊕ Σ p : P, Fin (s p)
  let A : Matrix (I×Fin m) J (ZMod ℓ) := fun x j => Sum.elim (M x.1 x.2) (fun k => T k.1 x k.2) j
  have gram (x y : I×Fin m) : (A*A.transpose) x y =
      (M x.1*(M y.1).transpose) x.2 y.2 + ∑ p, (T p*(T p).transpose) x y := by
    simp only [Matrix.mul_apply,J,Fintype.sum_sum_type,Fintype.sum_sigma,Matrix.transpose_apply,A,
      Sum.elim_inl,Sum.elim_inr]
  have sam (i : I) (x y : Fin m) : (A*A.transpose) (i,x) (i,y)=(M i*(M i).transpose) x y := by
    rw [gram]; simp only [T,part_self _ _ _ (uu _) (vv _),sum_const_zero,add_zero]
  have mix {i j : I} (ij : i<j) (x y : Fin m) : (A*A.transpose) (i,x) (j,y)=0 := by
    let q : P := ⟨(i,j),ij⟩
    rw [gram,Finset.sum_eq_single q]
    · rw [show (T q*(T q).transpose) (i,x) (j,y)=(U q*(V q).transpose) x y by
        simpa [q] using part_mixed q (U q) (V q) ij x y]
      rw [uv]; simp [W,q]
    · intro p _ ne
      have diff : p.val≠(i,j) := fun eq => ne (show p=q from Subtype.ext eq)
      simpa only [if_neg diff] using part_mixed p (U p) (V p) ij x y
    · simp
  have odd : OddRows A := by
    constructor
    · rintro x (j|⟨p,j⟩)
      · exact (good x.1).binary _ _
      · dsimp [A,T,part]
        split <;> first | exact bu p _ _ | split <;> first | exact bv p _ _ | exact Or.inl rfl
    · rintro ⟨i,x⟩; rw [sam]; exact (good i).self x
    · rintro ⟨i,x⟩ ⟨j,y⟩ ne
      rcases lt_trichotomy i j with ij|rfl|ji
      · exact mix ij x y
      · rw [sam]; exact (good i).mixed _ _ (fun eq => ne (congrArg (i,·) eq))
      · have symm := congrArg (fun B : Matrix _ _ _ => B (j,y) (i,x)) (Matrix.transpose_mul A A.transpose)
        simpa using symm.trans (mix ji y x)
  have bound (p : P) : (s p:ℝ) ≤ ((2*ℓ-1)*(ℓ-1)^2:ℕ)*r := by
    have le : (s p:ℝ) ≤ ((2*ℓ-1)*(ℓ-1)^2:ℕ)*(innerRank (W p):ℝ) := by exact_mod_cast size p
    exact le.trans (mul_le_mul_of_nonneg_left (mixedRank pos M small _ _ p.2.ne hr) (by positivity))
  have budget : Fintype.card J≤n := by
    rw [show Fintype.card J=m+∑ p, s p by simp [J,Fintype.card_sigma]]
    exact_mod_cast (show ((m+∑ p, s p:ℕ):ℝ)≤n by
      push_cast
      have := sum_le_sum (s:=univ) (fun (p:P) _ => bound p)
      simp only [sum_const,card_univ,nsmul_eq_mul] at this
      exact (add_le_add_right this (m:ℝ)).trans (by simpa only [correctionFactor,Nat.cast_mul,mul_assoc] using space))
  simpa [I] using odd.le_maxSize budget

end
end Oddtown
