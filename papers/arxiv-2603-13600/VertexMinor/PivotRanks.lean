import VertexMinor.RandomRank
import VertexMinor.PivotTransfer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace VertexMinor.Bipartite
set_option backward.isDefEq.respectTransparency false
open EvenDegeneracy.Random Finset Matrix Kernel Filter Real
open scoped Classical Topology
noncomputable section

/-- The ordered list specifies the actual edge used at each graph pivot. -/
inductive Follows {U V : Type*} : Ordered (U⊕V) → List (U×V) → Prop
  | nil (G) : Follows G []
  | cons {G : Ordered (U⊕V)} {u v L} (edge : G.graph.Adj (.inl u) (.inr v))
      (more : Follows (G.pivot _ _ edge) L) : Follows G ((u,v)::L)

theorem Legal.follows {U V : Type*} {A : Matrix U V Bit} {L} (ok : Legal A L) :
    Follows (ofMatrix A) L := by
  suffices aux : ∀ {G : Ordered (U⊕V)} {S T},
      Tracks G Function.Embedding.inl Function.Embedding.inr A S T →
      (∀ e∈L,e.1∈S ∧ e.2∈T) → Follows G L by
    apply aux (S:=Set.univ) (T:=Set.univ) _ (by simp)
    constructor
    · intro x _; exact ⟨x,rfl⟩
    · intro y _; simp [ofMatrix]
    · intro x _ y _; rcases bit_cases (A x y) with h|h <;> simp [of_adj,ofMatrix_adj,h]
  induction ok with
  | nil => intros; exact .nil _
  | @cons A u v L edge more ih =>
    intro G S T tr alive
    have now := alive (u,v) (by simp)
    apply Follows.cons (tr.live now.1 now.2 edge)
    apply ih (tr.next now.1 now.2 edge)
    have disj := (Legal.cons edge more).disjoint
    simp only [List.map_cons,List.nodup_cons] at disj
    intro e he
    obtain ⟨x,y⟩ := alive e (.tail _ he)
    exact ⟨⟨x,fun (h : e.1=u)=>disj.1.1 (h ▸ List.mem_map_of_mem he)⟩,
      ⟨y,fun (h : e.2=v)=>disj.2.1 (h ▸ List.mem_map_of_mem he)⟩⟩

def LongPivots {r : ℕ} (H : Fin r×Fin r→Bit) := ∃ L : List (Fin r×Fin r),
  r≤2*L.length ∧ (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup ∧ Follows (ofMatrix (Function.curry H)) L

/-- Rundström's answer, including the half-rank threshold for odd side lengths. -/
theorem question4_1 {p : ℝ} (hp : 0≤p) (hq : p≤1) {r : ℕ} (pos : 0<r) :
    prob (iidBits p hp hq (Fin r×Fin r)) (fun H=>¬LongPivots H) ≤
      2*exp (-(pStar p*(r:ℝ)/2)) := by
  let γ := r/2
  have lt : γ<r := by dsimp [γ]; omega
  apply (prob_mono _ _ (fun H=>Matrix.rank (Function.curry H)≤γ) ?_).trans ( (rank_probability lt hp hq).trans ?_)
  · intro H no
    by_contra! good
    obtain ⟨L,legal,len⟩ := rank_pivots (Matrix.of (Function.curry H))
    apply no
    exact ⟨L,by change L.length=Matrix.rank (Function.curry H) at len; dsimp [γ] at good; omega,
      legal.disjoint.1,legal.disjoint.2,legal.follows⟩
  · let q := pStar p
    have qpos : 0≤q := le_min hp (by linarith)
    have base : 0≤1-q := by dsimp [q,pStar]; linarith [min_le_left p (1-p)]
    have hhalf : 2*γ≤r := by dsimp [γ]; omega
    have gr : (γ:ℝ)<r := by exact_mod_cast lt
    have half : 2*(γ:ℝ)≤r := by exact_mod_cast hhalf
    have power := pow_le_pow_left₀ base (one_sub_le_exp_neg q) (r-γ)
    rw [←Real.exp_nat_mul,Nat.cast_sub lt.le] at power
    have decay : (1-q)^(r-γ)≤exp (-(q*r/2)) := power.trans (exp_le_exp.mpr (by nlinarith [mul_nonneg qpos (sub_nonneg.mpr half)]))
    rw [div_le_iff₀ (sub_pos.mpr gr)]
    exact (mul_le_mul_of_nonneg_left decay (Nat.cast_nonneg r)).trans
      (by nlinarith [mul_nonneg (exp_pos (-(q*r/2))).le (sub_nonneg.mpr half)])

/-- The probability of failing to find the disjoint edge sequence tends to zero as qr tends to infinity. -/
theorem long_pivots_whp (p : ℕ→ℝ) (hp : ∀r,0≤p r) (hq : ∀r,p r≤1)
    (large : Tendsto (fun r : ℕ=>pStar (p r)*r) atTop atTop) :
    Tendsto (fun r=>prob (iidBits (p r) (hp r) (hq r) (Fin r×Fin r)) (fun H=>¬LongPivots H)) atTop (𝓝 0) := by
  have grow := Filter.Tendsto.atTop_div_const (r:=2) (by norm_num : (0:ℝ)<2) large
  have decay := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using decay) (Eventually.of_forall fun _=>prob_nonneg ..)
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact question4_1 (hp r) (hq r) hr

end
end VertexMinor.Bipartite
