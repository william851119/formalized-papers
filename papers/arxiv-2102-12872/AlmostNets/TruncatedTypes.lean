import AlmostNets.PolySpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section
variable {q : ℕ} [Fact q.Prime]

def coefficientWindow (l w : ℕ) (f : Poly q) : Fin w → ZMod q := fun i => f.coeff (l+i.val)

def windowPolynomial (l w : ℕ) (c : Fin w → ZMod q) : Poly q :=
  ((degreeLTEquiv (ZMod q) w).symm c : Poly q)*X^l

theorem highPart_eq_window {l w : ℕ} (f : Poly q) (cap : f.degree < (l+w:ℕ)) :
    highPart l f=windowPolynomial l w (coefficientWindow l w f) := by
  ext i
  rw [highPart_coeff,windowPolynomial,coeff_mul_X_pow']
  by_cases small : i<l
  · simp [small,Nat.not_le_of_gt small]
  · have hli : l ≤ i := by omega
    simp only [small,if_false,hli,if_true]
    by_cases big : i<l+w
    · let j : Fin w := ⟨i-l,by omega⟩
      have h := congrFun ((degreeLTEquiv (ZMod q) w).apply_symm_apply (coefficientWindow l w f)) j
      change ((degreeLTEquiv (ZMod q) w).symm (coefficientWindow l w f) : Poly q).coeff j.val = coefficientWindow l w f j at h
      rw [h]
      simp only [coefficientWindow,j,Nat.add_sub_of_le hli]
    · have z := (degree_lt_iff_coeff_zero _ _).mp cap i (by omega)
      have z' := (degree_lt_iff_coeff_zero _ _).mp
        (mem_degreeLT.mp ((degreeLTEquiv (ZMod q) w).symm (coefficientWindow l w f)).property)
        (i-l) (by omega)
      rw [z,z']

def truncatedType (n K : ℕ) (A D : Poly q) : Poly q × Poly q := (highPart (n-K) A,highPart (n+1-3*K) D)

def possibleTypes (q n K : ℕ) [Fact q.Prime] : Finset (Poly q × Poly q) :=
  Finset.univ.image (fun c : (Fin K → ZMod q) × (Fin (3*K) → ZMod q) =>
    (windowPolynomial (n-K) K c.1, windowPolynomial (n+1-3*K) (3*K) c.2))

theorem possibleTypes_card (n K : ℕ) : (possibleTypes q n K).card≤q^(4*K) := by
  apply Finset.card_image_le.trans
  simp [Fintype.card_prod,←pow_add,show K+3*K=4*K by omega]

theorem truncatedType_mem {n K : ℕ} (A D : Poly q) (ha : A.degree < n) (hd : D.degree≤n) :
    truncatedType n K A D ∈ possibleTypes q n K := by
  apply Finset.mem_image.mpr
  refine ⟨(coefficientWindow (n-K) K A,coefficientWindow (n+1-3*K) (3*K) D),Finset.mem_univ _,?_⟩
  have h₁ : A.degree < ((n-K+K:ℕ):WithBot ℕ) := ha.trans_le (by exact_mod_cast (show n≤n-K+K by omega))
  have h₂ : D.degree < ((n+1-3*K+3*K:ℕ):WithBot ℕ) := hd.trans_lt
    (by exact_mod_cast (show n<n+1-3*K+3*K by omega))
  ext <;> first | exact congrArg (fun p : Poly q => p.coeff _) (highPart_eq_window A h₁).symm |
    exact congrArg (fun p : Poly q => p.coeff _) (highPart_eq_window D h₂).symm

theorem highPart_degree_eq {l : ℕ} (D : Poly q) (hD : D≠0) (hl : l≤D.natDegree) :
    (highPart l D).degree=D.degree := by
  have c : (highPart l D).coeff D.natDegree≠0 := by
    rw [highPart_coeff,if_neg (Nat.not_lt.mpr hl),coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hD
  have nz : highPart l D≠0 := by intro z; simp [z] at c
  rw [degree_eq_natDegree nz,degree_eq_natDegree hD]
  congr 1
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_natDegree (highPart_degree_le ..)) c

private theorem multiplier_small {n K : ℕ} (A D g h : Poly q)
    (hn : 2*K≤n) (ha : A.degree<n) (hd : n-K≤D.natDegree) (dz : D≠0)
    (hh : h.degree<(n+K:ℕ)) (hit : (A+g*D-h).degree<(n+K:ℕ)) : g.degree<(2*K:ℕ) := by
  by_cases gz : g=0
  · rw [gz,degree_zero]; exact WithBot.bot_lt_coe _
  have h₁ : (g*D).degree<(n+K:ℕ) := by
    have eq : g*D=(A+g*D-h)+(h-A) := by ring
    rw [eq]
    refine degree_add_le _ _ |>.trans_lt (max_lt hit ?_)
    · exact (degree_sub_le ..).trans_lt (max_lt hh (ha.trans_le (by exact_mod_cast Nat.le_add_right n K)))
  rw [degree_eq_natDegree (mul_ne_zero gz dz),natDegree_mul gz dz] at h₁
  rw [degree_eq_natDegree gz]
  exact_mod_cast (show g.natDegree<2*K by
    have hv : g.natDegree+D.natDegree<n+K := by exact_mod_cast h₁
    omega)

/-- Claim 3. The two polynomials meet exactly the same shifted block, including
when the cutoff n+1−3K truncates no coefficients. -/
theorem truncated_type_hit_at {n K m : ℕ} (ml : n-K≤m) (mu : m≤n+K) (A D g h : Poly q) (hK : 0<K) (hn : 2*K≤n)
    (ha : A.degree<n) (hd : n-K≤D.natDegree) (dz : D≠0) (hh : h.degree<(n+K:ℕ)) :
    (A+g*D-h).degree<(m:WithBot ℕ) ↔
      ((truncatedType n K A D).1+g*(truncatedType n K A D).2-h).degree<(m:WithBot ℕ) := by
  let l := n-K
  let s := n+1-3*K
  have hl : s≤D.natDegree := by dsimp [s]; omega
  have de := highPart_degree_eq D dz hl
  have dn : highPart s D ≠ 0 := by intro z; rw [z,degree_zero,eq_comm,degree_eq_bot] at de; exact dz de
  have degn : (highPart s D).natDegree=D.natDegree := natDegree_eq_natDegree de
  have ae : (highPart l A).degree<n := (highPart_degree_le ..).trans_lt ha
  have small : ∀ g : Poly q, g.degree<(2*K:ℕ) →
      ((A+g*D-h)-(highPart l A+g*highPart s D-h)).degree<(l:WithBot ℕ) := by
    intro u hu
    rw [show (A+u*D-h)-(highPart l A+u*highPart s D-h)=(A-highPart l A)+u*(D-highPart s D) by ring]
    apply (degree_add_le ..).trans_lt (max_lt (highPart_sub l A) ?_)
    by_cases z : D-highPart s D=0
    · simp [z]
    by_cases uz : u=0
    · simp [uz]
    have hw := highPart_sub s D
    rw [degree_eq_natDegree z] at hw
    rw [degree_eq_natDegree uz] at hu
    rw [degree_eq_natDegree (mul_ne_zero uz z),natDegree_mul uz z]
    exact_mod_cast (show u.natDegree+(D-highPart s D).natDegree<l by
      have h₁ : u.natDegree<2*K := by exact_mod_cast hu
      have h₂ : (D-highPart s D).natDegree<s := by exact_mod_cast hw
      dsimp [l,s] at *
      omega)
  have mlw : (l:WithBot ℕ)≤(m:WithBot ℕ) := by exact_mod_cast ml
  have muw : (m:WithBot ℕ)≤((n+K:ℕ):WithBot ℕ) := by exact_mod_cast mu
  change (A+g*D-h).degree<(m:WithBot ℕ) ↔ (highPart l A+g*highPart s D-h).degree<(m:WithBot ℕ)
  constructor
  · intro hit
    have hs := small g (multiplier_small A D g h hn ha hd dz hh (hit.trans_le muw))
    have eq : highPart l A+g*highPart s D-h=(A+g*D-h)-((A+g*D-h)-(highPart l A+g*highPart s D-h)) := by ring
    rw [eq]
    exact (degree_sub_le ..).trans_lt (max_lt hit (hs.trans_le mlw))
  · intro hit
    have hs := small g (multiplier_small (highPart l A) (highPart s D) g h hn ae (degn.symm ▸ hd) dn hh (hit.trans_le muw))
    have eq : A+g*D-h=((A+g*D-h)-(highPart l A+g*highPart s D-h))+(highPart l A+g*highPart s D-h) := by ring
    rw [eq]
    exact (degree_add_le ..).trans_lt (max_lt (hs.trans_le mlw) hit)

theorem truncated_type_hit_at_all {n K m : ℕ} (ml : n-K≤m) (mu : m≤n+K) (A D g h : Poly q)
    (hK : 0<K) (ha : A.degree<n) (hd : n-K≤D.natDegree) (dz : D≠0) (hh : h.degree<(n+K:ℕ)) :
    (A+g*D-h).degree<(m:WithBot ℕ) ↔
      ((truncatedType n K A D).1+g*(truncatedType n K A D).2-h).degree<(m:WithBot ℕ) := by
  by_cases high : 2*K≤n
  · exact truncated_type_hit_at ml mu A D g h hK high ha hd dz hh
  have kept : highPart (n+1-3*K) D=D := by
    ext i
    simp [Nat.sub_eq_zero_of_le (show n+1≤3*K by omega),highPart_coeff]
  have err : (A-highPart (n-K) A).degree<(m:WithBot ℕ) :=
    (highPart_sub _ _).trans_le (by exact_mod_cast ml)
  change (A+g*D-h).degree<(m:WithBot ℕ) ↔
    (highPart (n-K) A+g*highPart (n+1-3*K) D-h).degree<(m:WithBot ℕ)
  rw [kept]
  constructor
  · intro hit
    rw [show highPart (n-K) A+g*D-h=(A+g*D-h)-(A-highPart (n-K) A) by ring]
    exact (degree_sub_le ..).trans_lt (max_lt hit err)
  · intro hit
    rw [show A+g*D-h=(highPart (n-K) A+g*D-h)+(A-highPart (n-K) A) by ring]
    exact (degree_add_le ..).trans_lt (max_lt hit err)

theorem truncated_type_hit {n K : ℕ} (A D g h : Poly q) (hK : 0<K) (hn : 2*K≤n)
    (ha : A.degree<n) (hd : n-K≤D.natDegree) (dz : D≠0) (hh : h.degree<(n+K:ℕ)) :
    (A+g*D-h).degree<(n-K:ℕ) ↔
      ((truncatedType n K A D).1+g*(truncatedType n K A D).2-h).degree<(n-K:ℕ) :=
  truncated_type_hit_at le_rfl (by omega) A D g h hK hn ha hd dz hh

end
end AlmostNets
