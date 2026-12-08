import EntropyTuran.StarSampling
import KKEntropy.Disjoint
import Mathlib.Analysis.SpecificLimits.Normed

namespace EntropyTuran
open CliquePowers.Entropy Mixture Finset Real Filter
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V]

private theorem word_entropy_le (Q : Law V) (n : ℕ) (P : Law (Fin (n+1) → V))
    (marg : ∀ j, push P (fun x => x j) = Q) : nats P ≤ ((n:ℝ)+1)*nats Q := by
  induction n with
  | zero =>
    have inj : Function.Injective (fun x : Fin (0+1) → V => x 0) := by
      intro x y e; funext i; have : i = 0 := Fin.ext (by omega); simpa [this] using e
    have eq := nats_push_inj P _ inj
    rw [marg] at eq
    simpa using eq.ge
  | succ n ih =>
    let cut (x : Fin (n+1+1) → V) := (x 0,Fin.tail x)
    have inj : Function.Injective cut := by
      intro x y e; funext i
      exact Fin.cases (congrArg Prod.fst e) (fun j => congrFun (congrArg Prod.snd e) j) i
    have h := KKEntropy.joint_subadditive (push P cut)
    rw [nats_push_inj P cut inj,push_comp,push_comp] at h
    change nats P ≤ nats (push P (fun x => x 0)) + nats (push P Fin.tail) at h
    rw [marg] at h
    have tail := ih (push P Fin.tail) (fun j => by rw [push_comp]; exact marg j.succ)
    rw [Nat.cast_succ]
    linarith

private theorem star_overlap (G : SimpleGraph V) {r n : ℕ} (free : G.CliqueFree (r+1))
    (P : Fin n → Law (Fin n → V))
    (edges : ∀ i x, 0 < (P i).mass x → ∀ j < i, G.Adj (x j) (x i)) : overlapAtMost r P := by
  intro x
  let I := univ.filter (fun i => 0 < (P i).mass x)
  have pair {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : G.Adj (x i) (x j) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact edges j x (mem_filter.mp hj).2 i h
    · exact (edges i x (mem_filter.mp hi).2 j h).symm
  have inj : Set.InjOn x I := by
    intro i hi j hj eq
    by_contra ne
    exact (pair hi hj ne).ne eq
  have clique : G.IsClique (I.image x) := by
    intro a ha b hb ab
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact pair hi hj (fun e => ab (congrArg x e))
  change I.card ≤ r
  rw [←card_image_of_injOn inj]
  by_contra! large
  exact free.mono large _ ⟨clique,rfl⟩

private theorem geometric_bound {r : ℕ} (hr : 0<r) {p : ℝ} (pos : 0≤p)
    (cap : ∀ n : ℕ, ∑ i ∈ range n, p^i ≤ r) : p ≤ 1-1/(r:ℝ) := by
  have lt : p<1 := by
    by_contra! ge
    have low := sum_le_sum (s:=range (r+1)) (fun i _ => one_le_pow₀ ge (n:=i))
    have h := low.trans (cap (r+1))
    simp at h
    linarith
  have hinv : (1-p)⁻¹ ≤ (r:ℝ) := le_of_tendsto (hasSum_geometric_of_lt_one pos lt).tendsto_sum_nat
    (Eventually.of_forall cap)
  have h := (div_le_iff₀ (sub_pos.mpr lt)).mp (show 1/(1-p) ≤ (r:ℝ) by simpa using hinv)
  have := (div_le_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ)<r)).mpr (show 1 ≤ (1-p)*r by linarith)
  linarith

/-- Theorem 1.2. Bounded overlap of the star laws and entropy subadditivity
bound every finite geometric sum of the exponential entropy difference. -/
theorem theorem1_2 (G : SimpleGraph V) {r : ℕ} (hr : 0<r) (free : G.CliqueFree (r+1))
    (μ : Law (V × V)) (symm : push μ Prod.swap = μ)
    (edges : ∀ z, 0 < μ.mass z → G.Adj z.1 z.2) :
    exp (given μ Prod.snd Prod.fst - nats (push μ Prod.fst)) ≤ 1-1/(r:ℝ) := by
  let Q := push μ Prod.fst
  let h := given μ Prod.snd Prod.fst
  apply geometric_bound hr (exp_pos _).le
  intro n
  cases n with
  | zero => simp
  | succ n =>
    choose P star marg ent using claim4_1 G μ symm edges n
    obtain ⟨w,_,bound⟩ := lemma3_9 hr P (star_overlap G free P star)
    have upper := word_entropy_le Q n (mixture w P) (fun j =>
      common_marginal w P (fun x => x j) Q (fun i => marg i j))
    let c := exp (((n:ℝ)+1)*nats Q)
    have scale (i : Fin (n+1)) : exp (nats (P i)) = exp (h-nats Q)^i.val*c := by
      rw [ent,←exp_nat_mul,←exp_add]
      congr 1
      dsimp [Q,h]
      ring
    have total := bound.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr upper) (Nat.cast_nonneg _))
    simp only [scale,←sum_mul] at total
    have seriesBound : ∑ i : Fin (n+1), exp (h-nats Q)^i.val ≤ (r:ℝ) :=
      le_of_mul_le_mul_right total (exp_pos _)
    simpa only [Fin.sum_univ_eq_sum_range] using seriesBound

/-- The entropy inequality in base two, in the notation of the paper. -/
theorem theorem1_2_bits (G : SimpleGraph V) {r : ℕ} (hr : 0<r) (free : G.CliqueFree (r+1))
    (μ : Law (V × V)) (symm : push μ Prod.swap = μ)
    (edges : ∀ z, 0 < μ.mass z → G.Adj z.1 z.2) :
    given μ Prod.snd Prod.fst / log 2 - bits (push μ Prod.fst) ≤ log (1-1/(r:ℝ))/log 2 := by
  have bound := theorem1_2 G hr free μ symm edges
  have l := log_le_log (exp_pos _) bound
  rw [log_exp] at l
  rw [bits,←sub_div]
  exact div_le_div_of_nonneg_right l (log_pos (by norm_num)).le

end
end EntropyTuran
