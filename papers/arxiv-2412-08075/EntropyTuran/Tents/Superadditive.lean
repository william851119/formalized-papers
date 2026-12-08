import EntropyTuran.Tents.ApexLaw
import EntropyTuran.Tents.ProductBound

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Finset (Finset V)}

private theorem two_forests (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (dst : Uniform G k) (free : TwoTentFree G k) (A B : Finset (Fin k)) (cover : Aᶜ ⊆ B)
    (a b : Fin k) (ha : a ∉ A) (hb : b ∉ B) (ne : A.Nonempty) :
    exp (increment P (A.card+1)) + exp (increment P (B.card+1)) ≤
      exp (increment P ((A ∩ B).card+1)) := by
  obtain ⟨Q,qbase,qview,qfit,qent⟩ := sample_apex P symm A a ha
  obtain ⟨R,rbase,rview,rfit,rent⟩ := sample_apex P symm B b hb
  let X (i : Bool) := if i then Q else R
  have cap : overlapAtMost 1 X := by
    intro z
    have dis (hq : 0 < Q.mass z) (hr : 0 < R.mass z) := no_complementary_apex free dst ne
      ⟨a,mem_compl.mpr ha⟩ z.1 z.2 (qfit z hq) (fits_mono cover (rfit z hr))
    apply card_le_one.mpr
    intro x hx y hy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    cases x <;> cases y
    · rfl
    · exact (dis hy' hx').elim
    · exact (dis hx' hy').elim
    · rfl
  obtain ⟨w,_,low⟩ := lemma3_9 (by decide : 0 < 1) X cap
  let M := A ∩ B
  have ma : a ∉ M := fun h => ha (mem_inter.mp h).1
  have mb : b ∉ M := fun h => hb (mem_inter.mp h).2
  have base := common_marginal w X Prod.fst P (by intro j; cases j <;> simp [X,qbase,rbase])
  have view := common_marginal w X (apexView M) (marked P M a) (by
    intro j; cases j
    · exact (marked_drop P inter_subset_right R b rview).trans (marked_eq P symm M mb ma)
    · exact marked_drop P inter_subset_left Q a qview)
  have upper := apex_entropy_upper P symm M a ma (mixture w X) base view
  simp only [Fintype.sum_bool,X,Bool.false_eq_true,if_false,if_true,Nat.cast_one,one_mul] at low
  rw [qent,rent,exp_add,exp_add] at low
  have h := low.trans (exp_le_exp.mpr upper)
  rw [exp_add] at h
  apply (mul_le_mul_iff_right₀ (exp_pos (nats P))).mp
  linarith only [h]

/-- Lemma 7.2. A common sample of the two forests would yield an actual
homomorphism from the two-part tent. The mixture on their disjoint supports
has the same full base law and the same common partial-edge marginal. -/
theorem lemma7_2 (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (dst : Uniform G k)
    (free : TwoTentFree G k) (i j : ℕ) (ip : 0 < i) (jp : 0 < j) (le : i+j ≤ k) :
    ratio P i + ratio P j ≤ ratio P (i+j) := by
  let l : Fin k := ⟨i,by omega⟩
  let r : Fin k := ⟨k-j,by omega⟩
  let A := Ici l
  let B := Iio r
  let a : Fin k := ⟨0,by omega⟩
  have ha : a ∉ A := by change a ∉ Ici l; simp [a,l,ip.ne']
  have hb : r ∉ B := by simp [B]
  have cover : Aᶜ ⊆ B := by
    intro y hy
    have less : y < l := by simpa [A] using hy
    apply mem_Iio.mpr
    have ler : l ≤ r := by change i ≤ k-j; omega
    exact lt_of_lt_of_le less ler
  have h := two_forests P symm dst free A B cover a r ha hb ⟨l,mem_Ici.mpr le_rfl⟩
  have ca : A.card = k-i := Fin.card_Ici _
  have cb : B.card = k-j := Fin.card_Iio _
  have union_eq : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases e : y ∈ A
    · exact mem_union_left _ e
    · exact mem_union_right _ (cover (mem_compl.mpr e))
  have num := card_union_add_card_inter A B
  rw [union_eq,card_univ,Fintype.card_fin,ca,cb] at num
  have cm : (A ∩ B).card + 1 = k+1-(i+j) := by omega
  rw [cm,ca,cb,show k-i+1 = k+1-i by omega,show k-j+1=k+1-j by omega] at h
  simp only [ratio,exp_sub]
  rw [←add_div]
  exact div_le_div_of_nonneg_right h (exp_pos _).le

end
end EntropyTuran.Tents
