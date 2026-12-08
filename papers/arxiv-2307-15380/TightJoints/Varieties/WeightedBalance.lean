import TightJoints.LargestGap
import KKEntropy.FlatCountsBalance

namespace TightJoints.Varieties
open Finset Function
open KKEntropy.Questions.FlatCounts.Balance (lower lower_succ)
open scoped Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L]

private def rank (T : Finset ℝ) (x : ℝ) := (T.filter (·≤x)).card
private theorem rank_mono (T : Finset ℝ) : Monotone (rank T) := fun _ _ h => card_le_card
  (fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans h⟩)
private theorem rank_lt (T : Finset ℝ) {x y : ℝ} (hy : y∈T) (lt : x<y) : rank T x < rank T y := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨(fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans lt.le⟩),?_⟩
  intro eq
  have mem : y∈T.filter (·≤y) := mem_filter.mpr ⟨hy,le_rfl⟩
  rw [←eq] at mem
  exact lt.not_ge (mem_filter.mp mem).2

/-- A decrease in one upper-level rank dominates every increase
confined to smaller ranks, using an integer lexicographic score. -/
private theorem score_drop {U W : P→ℕ} (S : Finset P) (h : ℕ) {p : P}
    (upper : ∀ q∈S,W q≤U q) (lower' : ∀q∉S,W q≤h) (over : h<U p) (fall : W p<U p) :
    (∑q,(Fintype.card P+2)^(W q)) < ∑q,(Fintype.card P+2)^(U q) := by
  let J := Fintype.card P
  let B := J+2
  have pos : 0<B := by dsimp [B]; omega
  have bound (q : P) : B^(W q)≤B^(U q)+B^h := by
    by_cases yes : q∈S
    · exact (Nat.pow_le_pow_right pos (upper q yes)).trans (Nat.le_add_right ..)
    · exact (Nat.pow_le_pow_right pos (lower' q yes)).trans (Nat.le_add_left ..)
  let A := (univ : Finset P).erase p
  have excess := sum_le_sum (s:=A) (fun q _ => bound q)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at excess
  have size : A.card≤J := (card_le_card (erase_subset p univ)).trans_eq card_univ
  have error := Nat.mul_le_mul_right (B^h) size
  have ub := Nat.pow_le_pow_right pos (show W p≤U p-1 by omega)
  have lb := Nat.mul_le_mul_left (J+1) (Nat.pow_le_pow_right pos (show h≤U p-1 by omega))
  have exp : B^(U p)=B^(U p-1)*B := by conv_lhs => rw [show U p=U p-1+1 by omega,pow_succ]
  have positive := Nat.pow_pos pos (n:=h)
  have split (x : P→ℕ) : ∑q,B^(x q)=(∑q∈A,B^(x q))+B^(x p) := (sum_erase_add univ _ (mem_univ p)).symm
  change ∑q,B^(W q) < ∑q,B^(U q)
  rw [split,split,exp]
  change (∑q∈A,B^(W q))+B^(W p)<(∑q∈A,B^(U q))+B^(U p-1)*(J+2)
  nlinarith only [lb,ub,excess,error,positive]

omit [Fintype L] in
/-- The handicap equalization argument for real-valued increasing
objectives of finite integer interpolation counts. Only finitely many
objective values occur at a fixed polynomial degree. -/
theorem weighted_handicap (b : (P→ℤ)→P→L→ℕ) (F : P→(L→ℕ)→ℝ) (T : Finset ℝ)
    (finite : ∀a p,F p (b a p)∈T) (nonneg : ∀a p,0≤F p (b a p))
    (inc : ∀p,Monotone (F p)) {δ : ℝ} (δpos : 0≤δ)
    (high : ∀a S p,p∈S → ∀l,b (lower a S 1) p l≤b a p l)
    (low : ∀a S p,p∉S → ∀l,b a p l≤b (lower a S 1) p l)
    (change : ∀a S p,p∉S → F p (b (lower a S 1) p)≤F p (b a p)+δ)
    (rigid : ∀a S p,p∈S → 0<F p (b a p) → F p (b (lower a S 1) p)=F p (b a p) →
        b (lower a S 1) p=b a p)
    (conserve : ∀a S l,(∑p,b (lower a S 1) p l)=∑p,b a p l)
    (exhaust : ∀a (S : Finset P),S.Nonempty → S≠univ →
        ∃t p,p∈S ∧ F p (b (lower a S t) p)=0) :
    ∃a : P→ℤ,∀p q,F q (b a q)≤F p (b a p)+(Fintype.card P:ℝ)*δ := by
  let W (a : P→ℤ) (p : P) := F p (b a p)
  let R (a : P→ℤ) (p : P) := rank T (W a p)
  let score (a : P→ℤ) := ∑p,(Fintype.card P+2)^(R a p)
  have someScore : ∃k,∃a,score a=k := ⟨_,0,rfl⟩
  obtain ⟨α,eq⟩ := Nat.find_spec someScore
  have min (a) : score α≤score a := eq ▸ Nat.find_min' someScore ⟨a,rfl⟩
  refine ⟨α,fun p q => ?_⟩
  by_contra! large
  have J : (0:ℝ)<Fintype.card P := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have lt : W α p<W α q := by dsimp [W]; nlinarith only [large,mul_nonneg J.le δpos]
  obtain ⟨lo,hi,gap,⟨y,hy⟩,⟨z,hz⟩,dich,spread⟩ := TightJoints.GapEnergy.largest_gap (W α) lt
  have wide : lo+δ<hi := by
    have bound := spread q p
    change W α p+_*δ<W α q at large
    by_contra! rev
    have he := mul_le_mul_of_nonneg_left (show hi-lo≤δ by linarith) J.le
    linarith
  let S := univ.filter (fun p => hi≤W α p)
  have highW (p) (yes : p∈S) : hi≤W α p := (mem_filter.mp yes).2
  have lowW (p) (no : p∉S) : W α p≤lo := (dich p).resolve_right (fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩))
  have stable (a : P→ℤ) (fixed : b a=b α) : b (lower a S 1)=b α := by
    let β := lower a S 1
    have same (p) : W a p=W α p := by simp [W,fixed]
    have upper (p) (yes : p∈S) : W β p≤W a p := inc p (high a S p yes)
    have lower' (p) (no : p∉S) : W β p≤lo+δ := (change a S p no).trans (add_le_add ((same p).le.trans (lowW p no)) le_rfl)
    have preserve (p) (yes : p∈S) : W β p=W a p := by
      refine le_antisymm (upper p yes) (le_of_not_gt fun fall => ?_)
      have drop := score_drop (U:=R a) (W:=R β) (p:=p) S (rank T (lo+δ))
        (fun j h => rank_mono T (upper j h)) (fun j h => rank_mono T (lower' j h))
        (rank_lt T (finite a p) (wide.trans_le ((highW p yes).trans_eq (same p).symm)))
        (rank_lt T (finite a p) fall)
      have id : score a=score α := by simp [score,R,same]
      exact (not_lt_of_ge (min β)) (drop.trans_eq id)
    have up (p l) : b a p l≤b β p l := by
      by_cases yes : p∈S
      · have pos : 0<W a p := by
          have nn : 0≤W α y := nonneg α y
          have h := highW p yes
          linarith only [nn,hy,h,gap,same p]
        exact (congrFun (rigid a S p yes pos (preserve p yes)) l).ge
      · exact low a S p yes l
    have ident (p l) : b β p l=b a p l := by
      refine le_antisymm (le_of_not_gt fun strict => ?_) (up p l)
      exact (conserve a S l).symm.not_lt (sum_lt_sum (s:=univ) (fun j _ => up j l) ⟨p,mem_univ p,strict⟩)
    exact (funext fun p => funext (ident p)).trans fixed
  have forever (t : ℕ) : b (lower α S t)=b α := by
    induction t with
    | zero => rw [show lower α S 0=α by funext p; simp [lower]]
    | succ t ih => rw [lower_succ]; exact stable _ ih
  have inz : z∈S := mem_filter.mpr ⟨mem_univ _,hz.ge⟩
  have out : y∉S := fun h => gap.not_ge ((highW y h).trans_eq hy)
  obtain ⟨t,x,hx,zero⟩ := exhaust α S ⟨z,inz⟩ (fun eq => out (eq ▸ mem_univ y))
  rw [forever] at zero
  have nn := nonneg α y
  change 0≤W α y at nn
  change W α x=0 at zero
  linarith only [nn,hy,gap,highW x hx,zero]

end
end TightJoints.Varieties
