import VertexMinor.AlignProgram
import VertexMinor.AlignPivot

namespace VertexMinor.Bipartite.Align
open Matrix
open scoped Classical
noncomputable section
variable {L R : Type*}

/-- The transferred targets stay on their original labels throughout the pivot minor. -/
def oneInclusion (m t : ℕ) (L R : Type*) : Idx t L ⊕ R ↪ Idx m L ⊕ Idx t R where
  toFun
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr l) => .inl (.inr l)
    | .inr r => .inr (.inr r)
  inj' := by rintro ((i|l)|r) ((j|k)|s) h <;> simp_all

private theorem zero_minor (m : ℕ) (A : Mat (Idx m L) (Idx 0 R)) :
    (ofMatrix A).MinorOn (oneInclusion m 0 L R) (ofMatrix (finish A)) := by
  let l := (emptyIdx L).toEmbedding.trans (Function.Embedding.inr : L ↪ Idx m L)
  let r : R ↪ Idx 0 R := Function.Embedding.inr
  have same : oneInclusion m 0 L R=crossMap l r := by
    ext ((i|x)|x)
    · exact i.elim0
    · rfl
    · rfl
  rw [same]
  exact ⟨_,.refl,restrict_matrix A l r⟩

private theorem fail_comp (m t : ℕ) (L R : Type*) :
    (oneInclusion m (t+1) L R).trans (failIn m t L R)=oneInclusion (m+1) (t+1) L R := by
  ext ((i|x)|x) <;> rfl

private theorem success_comp (m t : ℕ) (L R : Type*) :
    (crossMap (rebase t L).toEmbedding (Function.Embedding.refl R)).trans
       ((oneInclusion m t (Option L) R).trans (successIn m t L R))=oneInclusion (m+1) (t+1) L R := by
  ext ((i|x)|x)
  · exact Fin.cases rfl (fun _=>rfl) i
  · rfl
  · rfl

/-- Each successful output of the adaptive procedure is an ordered pivot-minor
on the prescribed injection of original vertices. -/
theorem run_some_minor (m t : ℕ) {L : Type u} {R : Type v}
    (A : Mat (Idx m L) (Idx t R)) {B : Mat (Idx t L) R} (out : run m t A=some B) :
    (ofMatrix A).MinorOn (oneInclusion m t L R) (ofMatrix B) := by
  induction m generalizing t L with
  | zero =>
    cases t with
    | zero => simp only [run,Option.some.injEq] at out; subst B; exact zero_minor _ _
    | succ t => simp [run] at out
  | succ m ih =>
    cases t with
    | zero => simp only [run,Option.some.injEq] at out; subst B; exact zero_minor _ _
    | succ t =>
      rw [run] at out
      split at out
      next h =>
        cases smaller : run m t (successData m t L R A).2.2 with
        | none => simp [smaller] at out
        | some b =>
          simp only [smaller,Option.map_some,Option.some.injEq] at out
          subst B
          have basic := (success_minor m t A h).trans (ih _ _ smaller)
          have rel := reindex_minor b (rebase t L).symm (Equiv.refl R)
          rw [←success_comp]
          exact basic.trans rel
      next _ =>
        rw [←fail_comp]
        exact (failure_minor m t A).trans (ih _ _ out)

theorem success_range (m t : ℕ) : 0≤success m t ∧ success m t≤1 := by
  induction m generalizing t with
  | zero => cases t <;> norm_num [success]
  | succ m ih =>
    cases t with
    | zero => norm_num [success]
    | succ t => rw [success]; have := ih t; have := ih (t+1); constructor <;> linarith

private theorem failures_count {m : ℕ} (hm : 2≤m) (t : ℕ) :
    (1-success m t)*(2:ℝ)^m ≤ (m:ℝ)^t := by
  induction m,hm using Nat.le_induction generalizing t with
  | base =>
    rcases t with _|(_|t)
    · norm_num [success]
    · norm_num [success]
    · calc
        _ ≤ (2:ℝ)^2 := by have := (success_range 2 (t+2)).1; norm_num at *; linarith
        _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t+2 by omega)
  | succ m hm ih =>
    cases t with
    | zero => simp [success]
    | succ t =>
      have step : (1-success (m+1) (t+1))*(2:ℝ)^(m+1)=
          (1-success m t)*(2:ℝ)^m + (1-success m (t+1))*(2:ℝ)^m := by rw [success,pow_succ]; ring
      rw [step]
      calc
        _ ≤ (m:ℝ)^t+(m:ℝ)^(t+1) := add_le_add (ih t) (ih (t+1))
        _ = (m:ℝ)^t*(m+1) := by ring
        _ ≤ _ := by
          push_cast
          rw [pow_succ]
          gcongr
          linarith

theorem failure_bound {m t k : ℕ} (hm : 2≤m) (ht : t≤k) :
    1-success m t≤(m:ℝ)^k/(2:ℝ)^m := by
  apply (le_div_iff₀ (by positivity)).mpr
  exact (failures_count hm t).trans (pow_le_pow_right₀ (by exact_mod_cast (show 1≤m by omega)) ht)

end
end VertexMinor.Bipartite.Align
