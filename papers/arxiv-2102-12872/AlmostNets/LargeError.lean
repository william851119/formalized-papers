import AlmostNets.SmallGrid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

def fullGridEmbedding {d n q : ℕ} (hq : 2≤q) : Grid q d n ↪ Point d where
  toFun := gridPoint
  inj' x y h := by
    funext j
    have eq := congrFun h j
    have p : (q:ℝ)^n ≠ 0 := by positivity
    exact Fin.ext (by exact_mod_cast (div_left_inj' p).mp eq)

def fullGrid (q d n : ℕ) (hq : 2≤q) : Finset (Point d) := univ.map (fullGridEmbedding hq (n:=n))

theorem fullGrid_exact {d q n : ℕ} (hq : 2≤q) :
    IsAlmostNet q n ((Fintype.card (Grid q d n):ℝ)/(q:ℝ)^n) 0 (fullGrid q d n hq) := by
  classical
  have qp : 0<(q:ℝ)^n := by positivity
  refine (exact_net_iff _ _).mpr ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    exact (gridPoint_cube hq v).closed
  · simp [fullGrid,mul_div_cancel₀ _ qp.ne']
  · intro B hb
    rw [eq_div_iff qp.ne']
    have h := grid_event_count (n:=n) hq B hb
    have c : B.count (fullGrid q d n hq)=(gridEvent (n:=n) B).card := by
      simp only [BasicBox.count,fullGrid,Finset.filter_map,Finset.card_map]
      rfl
    rw [c]
    exact_mod_cast h

/-- Even after imposing n≥d, the printed first bound cannot be uniform up to ε=1. -/
def unrestrictedUpperError : Prop :=
  ∃ c : ℝ, 0<c ∧ ∃ D : ℕ, ∀ (d q n : ℕ) (m ε : ℝ) (P : Finset (Point d)),
    D≤d → 2≤d → 2≤q → d≤n → 0<m → 0<ε → ε<1 → 1/(2*Real.sqrt d)≤ε →
    IsAlmostNet q n m ε P →
    c*Real.log d ≤ m*((q:ℝ)^2*ε^2*Real.log (1/ε))

theorem refute_unrestrictedUpperError : ¬ unrestrictedUpperError := by
  rintro ⟨c,hc,D,h⟩
  let d := max D 2
  have hd : 2≤d := le_max_right _ _
  let m := (Fintype.card (Grid 2 d d):ℝ)/(2:ℝ)^d
  have mpos : 0<m := by simp only [m,Grid,Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Finset.card_univ]; positivity
  have dl : 0<Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1<d by omega))
  let u := min (Real.log 2) (c*Real.log d/(8*m))
  have up : 0<u := lt_min (Real.log_pos (by norm_num)) (by positivity)
  let ε := Real.exp (-u)
  have ep : 0<ε := Real.exp_pos _
  have es : ε<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos up)
  have eh : (1/2:ℝ)≤ε := by
    have u₂ : u≤Real.log 2 := min_le_left _ _
    rw [show (1/2:ℝ)=Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.mpr (neg_le_neg u₂)
  have sq : 1≤Real.sqrt (d:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    exact_mod_cast (show 1≤d by omega)
  have first : 1/(2*Real.sqrt (d:ℝ))≤ε := by
    apply le_trans _ eh
    apply (div_le_iff₀ (by linarith : 0<2*Real.sqrt (d:ℝ))).mpr
    linarith
  have net := (fullGrid_exact (d:=d) (n:=d) (q:=2) (by decide)).mono mpos.le ep.le
  have hh := h d 2 d m ε _ (le_max_left _ _) hd (by decide) le_rfl mpos ep es first net
  have loge : Real.log (1/ε)=u := by simp [ε]
  rw [loge] at hh
  have esq : ε^2≤1 := by simpa using pow_le_pow_left₀ ep.le es.le 2
  have tri := mul_le_mul_of_nonneg_right esq (mul_nonneg mpos.le up.le)
  have tiny := (le_div_iff₀ (show 0<8*m by positivity)).mp (min_le_right (Real.log 2) (c*Real.log d/(8*m)))
  change u*(8*m) ≤ c*Real.log d at tiny
  norm_num at hh
  nlinarith [mul_pos hc dl]

end
end AlmostNets
