import VertexMinor.BipartiteSizes
import VertexMinor.BipartiteUnion
import EvenDegeneracy.Random.Failure

namespace VertexMinor.Bipartite
set_option backward.isDefEq.respectTransparency false
open Finset Matrix Real Filter EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical Topology
noncomputable section

theorem probability_of_fixed {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {k : ℕ} (P : Law ((I×J)→Bit)) {C : ℝ} (nn : 0≤C)
    (fixed : ∀ {u v l r : ℕ}, u+v+l+r=k → ∀(f : Fin v⊕Fin l ↪ I) (g : Fin u⊕Fin r ↪ J)
      (Y : Matrix (Fin u⊕Fin l) (Fin v⊕Fin r) Bit), prob P (fun A=>
        ¬(ofMatrix (Function.curry A)).MinorOn (labels f g) (ofMatrix Y))≤C) :
    prob P (fun A=>¬PivotUniversal (ofMatrix (Function.curry A)) k) ≤
      ((Fintype.card I+Fintype.card J:ℕ):ℝ)^k*(2:ℝ)^(k^2+k)*C := by
  apply target_bound (I:=I) (J:=J) k P nn
  intro f H
  obtain ⟨u,v,l,r,i,j,e,Y,size,place,pattern⟩ := represent f H
  have cap := fixed (by simpa using size) i j Y
  have back (A : I×J→Bit) (hit : (ofMatrix (Function.curry A)).MinorOn (labels i j) (ofMatrix Y)) :
      (ofMatrix (Function.curry A)).MinorOn f H := by
    apply minor_relabel _ H f e
    rwa [place,pattern]
  exact (prob_mono _ _ _ (fun A h hit=>h (back A hit))).trans cap

private theorem universal_zero {V : Type*} (G : Ordered V) : PivotUniversal G 0 := by
  intro S size H
  rw [card_eq_zero] at size
  subst S
  refine ⟨G,.refl,?_⟩
  apply Ordered.ext
  · ext x; exact (notMem_empty _ x.prop).elim
  · ext x; exact (notMem_empty _ x.prop).elim

def success (a b k : ℕ) (p : ℝ) (hp : 0≤p) (hq : p≤1) : ℝ :=
  prob (iidBits p hp hq (Fin a×Fin b)) (fun A=>PivotUniversal (ofMatrix (Function.curry A)) k)

theorem whp_of_bound (a b k : ℕ→ℕ) (p : ℕ→ℝ) (hp : ∀n,0≤p n) (hq : ∀n,p n≤1)
    (grow : Tendsto a atTop atTop) (balanced : ∀ᶠ n : ℕ in atTop,b n≤a n)
    (range : ∀ᶠ n : ℕ in atTop, (k n:ℝ)≤min (pStar (p n)*sqrt (b n))
      ((pStar (p n))^2*b n/log (a n))/262144)
    (finite : ∀n, b n≤a n → 4096≤(pStar (p n))^2*b n →
      (k n:ℝ)≤pStar (p n)*sqrt (b n)/262144 → (k n:ℝ)*log (a n)≤(pStar (p n))^2*b n/262144 →
      1-6*exp (-((pStar (p n))^2*b n)/65536) ≤ success (a n) (b n) (k n) (p n) (hp n) (hq n)) :
    Tendsto (fun n=>success (a n) (b n) (k n) (p n) (hp n) (hq n)) atTop (𝓝 1) := by
  have logs : Tendsto (fun n=>log (a n:ℝ)) atTop atTop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have limit : Tendsto (fun n=>1-6*exp (-log (a n:ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp logs)).const_mul 6)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' limit tendsto_const_nhds _ (Eventually.of_forall (fun _=>prob_le_one ..))
  filter_upwards [balanced,range,logs.eventually_ge_atTop 1] with n bal two logLarge
  change 1≤log (a n:ℝ) at logLarge
  by_cases zero : k n=0
  · have full : success (a n) (b n) (k n) (p n) (hp n) (hq n)=1 := by
      rw [zero]
      simp [success,prob,universal_zero,Law.total]
    change 1-6*exp (-log (a n:ℝ)) ≤ success (a n) (b n) (k n) (p n) (hp n) (hq n)
    rw [full]
    linarith [exp_pos (-log (a n:ℝ))]
  · let z := (pStar (p n))^2*b n
    have lp : 0<log (a n:ℝ) := by linarith
    have x := (le_div_iff₀ (by norm_num : (0:ℝ)<262144)).mp two
    have one : (1:ℝ)≤k n := by exact_mod_cast (show 1≤k n by omega)
    have lin : (k n:ℝ)*log (a n)≤z/262144 := by
      have e := (le_div_iff₀ lp).mp (x.trans (min_le_right ..))
      change _≤(pStar (p n))^2*b n/262144
      linarith
    have sig : 262144*log (a n:ℝ) ≤ z := by
      have y := mul_le_mul_of_nonneg_right one lp.le
      nlinarith
    have bound := finite n bal (by change 4096≤z; linarith)
      ((le_div_iff₀ (by norm_num)).mpr (x.trans (min_le_left ..))) lin
    apply le_trans _ bound
    have e := exp_le_exp.mpr (show -z/65536≤ -log (a n:ℝ) by linarith)
    change _ ≤ 1-6*exp (-z/65536)
    linarith

end
end VertexMinor.Bipartite
