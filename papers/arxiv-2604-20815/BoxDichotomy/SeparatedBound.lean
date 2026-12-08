import BoxDichotomy.ConstraintDescent
import BoxDichotomy.ConstraintSizes
import BoxDichotomy.CoverScale
import BoxDichotomy.CanonicalExtremum

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
universe u

namespace Constraints
variable {P : Type*} [Fintype P] {V : P→Type*} [∀i,Fintype (V i)]

/-- The outer induction removes a noncomplete pair. With all constraints still present,
the inner induction reduces the sum of the part sizes. -/
theorem separated_induction {B : Family P V} (sep : Separated B) {t : ℕ} (free : Free B t)
    (hd : 2≤Fintype.card P) (ht : 2≤t) {b K : ℕ} (hb : 2≤b) (kp : 0<K)
    (lim : Cover.countBound (Fintype.card P) b≤K) (two : K^2≤b^3) (three : K^3≤b^4)
    (S : Domains V) : (tuples B S).card ≤ (K^3*(b+27))^((constraints B S).card+1)*g t (sizes S) := by
  let M := K^3*(b+27)
  have mpos : 0<M := Nat.mul_pos (pow_pos kp _) (by omega)
  have mult : K^3≤M := Nat.le_mul_of_pos_right _ (by omega : 0<b+27)
  have offset : 27≤M := (show 27≤b+27 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos kp 3))
  have base (u : ℕ) : M≤M^(u+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos mpos _)
  letI : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  suffices all : ∀ u v : ℕ,∀ S : Domains V,(constraints B S).card≤u → (∑i,sizes S i)≤v →
      (tuples B S).card ≤ M^(u+1)*g t (sizes S) by
    exact all _ _ S le_rfl le_rfl
  intro u
  induction u using Nat.strong_induction_on with
  | h u outer =>
    intro v
    induction v using Nat.strong_induction_on with
    | h v inner =>
      intro S nc total
      by_cases empty : (tuples B S).card=0
      · simp only [empty,Nat.zero_le]
      rcases constraint_plan B S with ⟨j,star⟩|⟨L,mem,type⟩
      · exact (restricted_count sep free hd ht S j star).trans (Nat.mul_le_mul_right _ (offset.trans (base u)))
      have data : L.length≤3 ∧ ∃ k:ℕ,0<k ∧ K^L.length≤b^k ∧ ∀j,k≤∑i∈univ.erase j,visits L i := by
        rcases type with ⟨len,count⟩|⟨len,count⟩
        · exact ⟨by omega,3,by decide,len ▸ two,count⟩
        · exact ⟨by omega,4,by decide,len ▸ three,count⟩
      obtain ⟨atMost,k,kpos,scale,survive⟩ := data
      obtain ⟨T,sub,gain,result⟩ := tile_path B hb lim kp L
        (fun e he=>((mem_constraint ..).mp (mem e he)).1) S (Nat.pos_of_ne_zero empty)
      have mono : g t (sizes T)≤g t (sizes S) := by
        simpa using g_contraction t 1 0 (by decide) (sizes S) (sizes T) (fun _=>0)
          (fun i=>by simpa [sizes] using card_le_card (sub i)) (fun _=>Nat.zero_le _)
      have scale3 := Nat.pow_le_pow_right kp atMost
      apply gain.trans
      rcases result with ⟨j,small⟩|⟨e,em,complete⟩|shrunk
      · have cnt := (product_count B T).trans (small_product t b (by omega) (sizes T) j small.le)
        calc K^L.length*(tuples B T).card ≤ K^L.length*(b*g t (sizes T)) := Nat.mul_le_mul_left _ cnt
             _ = (K^L.length*b)*g t (sizes T) := (Nat.mul_assoc ..).symm
             _ ≤ M^(u+1)*g t (sizes S) := Nat.mul_le_mul ((Nat.mul_le_mul scale3 (by omega : b≤b+27)).trans (base u)) mono
      · have proper : constraints B T ⊂ constraints B S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨constraints_mono B sub,fun eq=>complete (eq ▸ mem e em)⟩
        let q := (constraints B T).card
        have less : q<u := (card_lt_card proper).trans_le nc
        have cnt := outer q less _ T le_rfl le_rfl
        have coeff : K^L.length*M^(q+1) ≤ M^(u+1) := calc
          _ ≤ M*M^(q+1) := Nat.mul_le_mul_right _ (scale3.trans mult)
          _ = M^(q+1+1) := (pow_succ' M _).symm
          _ ≤ M^(u+1) := Nat.pow_le_pow_right mpos (by omega)
        calc K^L.length*(tuples B T).card ≤ K^L.length*(M^(q+1)*g t (sizes T)) := Nat.mul_le_mul_left _ cnt
             _ = (K^L.length*M^(q+1))*g t (sizes T) := (Nat.mul_assoc ..).symm
             _ ≤ M^(u+1)*g t (sizes S) := Nat.mul_le_mul coeff mono
      · have pT : 0<(tuples B T).card := by
          by_contra! h
          rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at gain
          omega
        have desc := size_descent hb sub pT _ shrunk (visits_positive kpos survive)
        have cnt := inner _ (desc.trans_le total) T ((card_le_card (constraints_mono B sub)).trans nc) le_rfl
        have contract := (Nat.mul_le_mul_right (g t (sizes T)) scale).trans
          (g_contraction t b k (by omega) _ _ _ shrunk survive)
        calc K^L.length*(tuples B T).card ≤ K^L.length*(M^(u+1)*g t (sizes T)) := Nat.mul_le_mul_left _ cnt
             _ = M^(u+1)*(K^L.length*g t (sizes T)) := Nat.mul_left_comm ..
             _ ≤ M^(u+1)*g t (sizes S) := Nat.mul_le_mul_left _ contract

end Constraints

/-- Proposition 4.4. The constant is chosen before the forbidden size, part sizes, and
the families of separated boxes, and depends only on the dimension. -/
theorem proposition4_4 (d : ℕ) (hd : 2≤d) :
    ∃ M : ℕ,0<M ∧ ∀ {P : Type u} [Fintype P],Fintype.card P=d →
      ∀ t : ℕ,2≤t → ∀ n : P→ℕ,separatedZ n t ≤ M*g t n := by
  obtain ⟨b,hb,two,three⟩ := Cover.exists_scale d
  let K := Cover.countBound d b
  have kp : 0<K := by dsimp [K,Cover.countBound,Cover.sizeFactor]; positivity
  let M := K^3*(b+27)
  have pos : 0<M := Nat.mul_pos (pow_pos kp _) (by omega)
  refine ⟨M^(d*d+1),pow_pos pos _,?_⟩
  intro P _ dim t ht n
  apply csSup_le'
  rintro _ ⟨B,sep,free,rfl⟩
  let S : Constraints.Domains (fun i=>Fin (n i)) := fun _=>univ
  have cnt := Constraints.separated_induction sep free (dim ▸ hd) ht hb kp (by rw [dim]) two three S
  have card : (Constraints.constraints B S).card≤d*d := by
    simpa only [Fintype.card_prod,dim] using card_le_univ (Constraints.constraints B S)
  have eq : Constraints.tuples B S=univ.filter (Edge B) := by ext; simp [Constraints.tuples,S]
  have sz : Constraints.sizes S = n := funext (fun i=>by simp [S,Constraints.sizes])
  rw [eq,sz] at cnt
  exact cnt.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (Nat.add_le_add_right card 1)))

end
end BoxDichotomy
