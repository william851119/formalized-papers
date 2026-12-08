import TightJoints.GapIteration
import TightJoints.LargestGap
import TightJoints.GapCrossing
import Mathlib.Topology.Instances.EReal.Lemmas

namespace TightJoints.GapEnergy
open Finset Set Filter
open scoped Classical Topology
noncomputable section
variable {S : Type*} [Fintype S]

/-- Scale a specified group of positive weights by the common factor r. -/
def scaled (U : Finset S) (z : S → ℝ) (r : ℝ) (s : S) := if s∈U then r*z s else z s

/-- Lemma 3.13. The one-sided limit ordering is used only through the
existence of a positive scale at which the order of the two groups reverses. -/
theorem equalize (g : (S → ℝ) → S → ℝ)
    (continuous : ContinuousOn g {z | ∀ s, 0<z s})
    (total : ℝ) (sum_g : ∀ z, (∀ s, 0<z s) → ∑ s, g z s = total)
    (monotone : ∀ U : Finset S, U.Nonempty → Uᶜ.Nonempty → ∀ z : S → ℝ, (∀ s, 0<z s) →
      (∀ s∈U, MonotoneOn (fun r => g (scaled U z r) s) (Ioc 0 1)) ∧
      (∀ s∉U, AntitoneOn (fun r => g (scaled U z r) s) (Ioc 0 1)))
    (reverse : ∀ U : Finset S, U.Nonempty → Uᶜ.Nonempty → ∀ z : S → ℝ, (∀ s, 0<z s) →
      ∃ a∈Ioc (0:ℝ) 1, ∃ b∉U, ∃ c∈U, g (scaled U z a) c ≤ g (scaled U z a) b) :
    ∃ z : ℕ → S → ℝ, (∀ n s, 0<z n s) ∧
      ∀ s, Tendsto (fun n => g (z n) s) atTop (𝓝 (total/Fintype.card S)) := by
  classical
  cases isEmpty_or_nonempty S with
  | inl empty => exact ⟨fun _ _ => 1,fun _ _ => zero_lt_one,fun s => isEmptyElim s⟩
  | inr nonempty =>
    let N : ℝ := Fintype.card S
    have one : 1≤N := Nat.one_le_cast.mpr (Fintype.card_pos (α:=S))
    have pos : 0<N := zero_lt_one.trans_le one
    let μ := total/N
    let θ := 1-1/(2*N^3)
    have cube : 1≤N^3 := one_le_pow₀ one
    have coeff : 0<2*N^3 := by positivity
    have tn : 0≤θ := sub_nonneg.mpr ((div_le_one coeff).mpr (by linarith))
    have tl : θ<1 := sub_lt_self _ (one_div_pos.mpr coeff)
    let W := {z : S → ℝ // ∀ s,0<z s}
    have step (z : W) : ∃ y : W, energy (g y.val) μ ≤ θ*energy (g z.val) μ := by
      let f := g z.val
      have mean : ∑ s, f s=N*μ := by rw [sum_g z.val z.property]; dsimp [μ]; field_simp
      by_cases gap : ∃ p q, f p<f q
      · obtain ⟨p,q,h⟩ := gap
        obtain ⟨lo,hi,lt,⟨b₀,hb₀⟩,⟨a₀,ha₀⟩,apart,spread⟩ := largest_gap f h
        let U := univ.filter (fun s => hi≤f s)
        have inside (s : S) : s∈U ↔ hi≤f s := by simp [U]
        have above := (inside a₀).mpr ha₀.ge
        have below : b₀∉U := fun h => lt.not_ge ((inside b₀).mp h |>.trans hb₀.le)
        have hn : U.Nonempty := ⟨a₀,above⟩
        have hc : Uᶜ.Nonempty := ⟨b₀,mem_compl.mpr below⟩
        have small {b : S} (hb : b∉U) := (apart b).resolve_right (fun h => hb ((inside b).mpr h))
        let w (r : ℝ) := g (scaled U z.val r)
        have at_one : w 1=f := congrArg g (funext fun s => by simp [scaled])
        obtain ⟨a,ha,b,hb,c,hc',order⟩ := reverse U hn hc z.val z.property
        have scaled_pos (r : ℝ) (hr : 0<r) (s : S) : 0<scaled U z.val r s := by
          by_cases h : s∈U
          · simpa only [scaled,if_pos h] using mul_pos hr (z.property s)
          · simpa only [scaled,if_neg h] using z.property s
        have path : Continuous (scaled U z.val) := continuous_pi fun s => by
          by_cases h : s∈U
          · simp only [scaled,if_pos h]
            fun_prop
          · simpa only [scaled,if_neg h] using (continuous_const : Continuous (fun _ : ℝ => z.val s))
        have map := continuous.comp path.continuousOn
          (show MapsTo (scaled U z.val) (Icc a 1) {y | ∀ s, 0<y s} from
           fun r hr s => scaled_pos r (ha.1.trans_le hr.1) s)
        have coords (s : S) : ContinuousOn (fun r => w r s) (Icc a 1) :=
          (continuous_apply s).comp_continuousOn map
        obtain ⟨r,hr,cut,lower,upper,⟨i,hiU,ei⟩,⟨j,hjU,ej⟩⟩ := crossing w U ha.2 hn hc coords
          (by rw [at_one]; exact fun b hb c hc => (small hb).trans (lt.le.trans ((inside c).mp hc)))
          ⟨b,hb,c,hc',order⟩
        have rp := ha.1.trans_le hr.1
        let y : W := ⟨scaled U z.val r,scaled_pos r rp⟩
        have same : ∑ s, f s=∑ s, w r s := (sum_g z.val z.property).trans (sum_g y.val y.property).symm
        obtain ⟨down,up⟩ := monotone U hn hc z.val z.property
        have endpt : (1:ℝ)∈Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
        have time : r∈Ioc (0:ℝ) 1 := ⟨rp,hr.2⟩
        have dec := decrease f (w r) U i j μ cut (hi-lo) same
          (fun s hs => ⟨lower s hs,at_one ▸ down s hs time endpt hr.2⟩)
          (fun s hs => ⟨at_one ▸ up s hs time endpt hr.2,upper s hs⟩) hiU hjU ei ej
          (sub_nonneg.mpr lt.le) (sub_le_sub ((inside i).mp hiU) (small hjU))
        have variance := variance_bound f μ (hi-lo) mean spread
        refine ⟨y,?_⟩
        change energy (w r) μ ≤ (1-1/(2*N^3))*energy f μ
        have div : energy f μ /(2*N^3) ≤ (hi-lo)^2/2 := (div_le_iff₀ coeff).mpr (by
          change energy f μ ≤ N^3*(hi-lo)^2 at variance
          nlinarith only [variance])
        rw [sub_mul,one_mul,one_div_mul_eq_div]
        linarith only [dec,div]
      · let s := Classical.arbitrary S
        have eq (i : S) : f i=f s := le_antisymm (le_of_not_gt (fun h => gap ⟨s,i,h⟩))
          (le_of_not_gt (fun h => gap ⟨i,s,h⟩))
        simp_rw [eq] at mean
        simp only [sum_const,card_univ,nsmul_eq_mul] at mean
        have eqμ : f s=μ := (mul_left_cancel₀ pos.ne' mean)
        have zero : energy f μ=0 := by simp [energy,eq,eqμ]
        exact ⟨z,by change energy f μ ≤ θ*energy f μ; rw [zero,mul_zero]⟩
    obtain ⟨z,h⟩ := iterate (fun w : W => g w.val) ⟨fun _ => 1,fun _ => zero_lt_one⟩ μ θ tn tl step
    exact ⟨fun n => (z n).val,fun n => (z n).property,h⟩

/-- The limit formulation of Lemma 3.13. Extended-real one-sided limits
also allow monotone coordinates to diverge as the scale goes to zero. -/
theorem lemma3_13 (g : (S → ℝ) → S → ℝ)
    (continuous : ContinuousOn g {z | ∀ s, 0<z s})
    (total : ℝ) (sum_g : ∀ z, (∀ s, 0<z s) → ∑ s, g z s = total)
    (conditions : ∀ (U : Finset S) (upper : U.Nonempty) (lower : Uᶜ.Nonempty),
      ∀ z : S → ℝ, (∀ s, 0<z s) →
      (∀ s∈U, MonotoneOn (fun r => g (scaled U z r) s) (Ioc 0 1)) ∧
      (∀ s∉U, AntitoneOn (fun r => g (scaled U z r) s) (Ioc 0 1)) ∧
      ∃ l : S → EReal, (∀ s, Tendsto (fun r => (g (scaled U z r) s : EReal)) (𝓝[>] 0) (𝓝 (l s))) ∧
        U.inf' upper l < Uᶜ.sup' lower l) :
    ∃ z : ℕ → S → ℝ, (∀ n s, 0<z n s) ∧
      ∀ s, Tendsto (fun n => g (z n) s) atTop (𝓝 (total/Fintype.card S)) := by
  apply equalize g continuous total sum_g
  · intro U hn hc z hp
    have h := conditions U hn hc z hp
    exact ⟨h.1,h.2.1⟩
  · intro U hn hc z hp
    obtain ⟨l,limits,lt⟩ := (conditions U hn hc z hp).2.2
    obtain ⟨c,hc',eqc⟩ := exists_mem_eq_inf' hn l
    obtain ⟨b,hb,eqb⟩ := exists_mem_eq_sup' hc l
    rw [eqc,eqb] at lt
    have near := (limits c).eventually_lt (limits b) lt
    obtain ⟨a,ha,order⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)) near).exists
    exact ⟨a,ha,b,mem_compl.mp hb,c,hc',(EReal.coe_lt_coe_iff.mp order).le⟩

end
end TightJoints.GapEnergy
