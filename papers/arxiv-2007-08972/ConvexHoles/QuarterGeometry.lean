import ConvexHoles.PrefixCounts
import ConvexHoles.HortonSelection
import Mathlib.Tactic.FinCases

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

namespace FiveDimensionalNet

abbrev depth (a : Fin 4 → Prefix) := ∑ i, (a i).len

abbrev parents (a : Fin 4 → Prefix) (i : Fin 4) := (a i).parent

abbrev box {m : ℕ} (Y : Finset (BinaryPoint 5 m)) (p : Prefix) (a : Fin 4 → Prefix) :=
  prefixCell Y (Fin.cons p a)

abbrev quarter (p : Prefix) := (p.child false).child false

theorem mem_box {m : ℕ} {Y : Finset (BinaryPoint 5 m)} {p : Prefix} {a : Fin 4 → Prefix}
    {x : BinaryPoint 5 m} :
    x ∈ box Y p a ↔ x∈Y ∧ p.Matches (x 0) ∧ ∀ i, (a i).Matches (x i.succ) := by
  simp [box, prefixCell, Fin.forall_fin_succ]

theorem parent_depth_le (a : Fin 4 → Prefix) : depth a ≤ depth (parents a)+4 := by
  have step (i : Fin 4) : (a i).len ≤ (parents a i).len+1 := by
    change _ ≤ (a i).len-1+1
    omega
  simpa [depth, sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => step i)

theorem tail_positive {a : Fin 4 → Prefix} (tight : depth a=depth (parents a)+4)
    (i : Fin 4) : 0<(a i).len := by
  simp only [depth, parents, Prefix.parent, Prefix.ofWord, Fin.sum_univ_succ] at tight
  fin_cases i <;> simp_all <;> omega

theorem box_cap {m n : ℕ} {Y : Finset (BinaryPoint 5 m)} (net : BinaryAlmostNet Y n 2 0)
    (p : Prefix) (a : Fin 4 → Prefix) {e : ℕ} (exp : n-(p.len+depth a)≤e) :
    (box Y p a).card ≤ 2^e*2 := by
  have bound := cell_upper_all net (Fin.cons p a)
  rw [Fin.sum_univ_succ] at bound
  change ((box Y p a).card:ℝ) ≤ 2^(n-(p.len+depth a))*((1+0)*2) at bound
  norm_num at bound
  exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) exp) (by norm_num : (0:ℝ)≤2))

theorem box_count {m n : ℕ} {Y : Finset (BinaryPoint 5 m)} (net : BinaryAlmostNet Y n 2 0)
    (p : Prefix) (a : Fin 4 → Prefix) {e : ℕ} (exp : n=p.len+depth a+e) :
    (box Y p a).card = 2^e*2 := by
  have total : (∑ i, ((Fin.cons p a : Fin 5 → Prefix) i).len)=p.len+depth a := by
    simp [depth,Fin.sum_univ_succ]
  have bounds := net.boxes (Fin.cons p a) (by rw [total]; omega)
  rw [total,show n-(p.len+depth a)=e by omega] at bounds
  change 2^e*((1-0)*2:ℝ) ≤ ((box Y p a).card:ℝ) ∧
    ((box Y p a).card:ℝ) ≤ 2^e*((1+0)*2:ℝ) at bounds
  norm_num at bounds
  exact_mod_cast le_antisymm bounds.2 bounds.1

theorem quarter_parent {m : ℕ} {p : Prefix} {x : BinaryWord m}
    (hx : (quarter p).Matches x) : p.Matches x := by
  have toParent {q : Prefix} (h : (q.child false).Matches x) : q.Matches x := by
    simpa only [Prefix.parent_child] using Prefix.matches_parent h
  exact toParent (toParent hx)

/-- Within one first-coordinate bin, the first quarter is an initial segment. -/
theorem quarter_initial {m : ℕ} {p : Prefix} {x y : BinaryWord m}
    (hx : (quarter p).Matches x) (hy : p.Matches y) (order : y.val≤x.val) :
    (quarter p).Matches y := by
  have len : (quarter p).len=p.len+2 := rfl
  have addr : (quarter p).addr.val=4*p.addr.val := by
    simp [quarter,Prefix.child]
    omega
  obtain ⟨fit,hx⟩ := hx
  rw [len] at fit
  rw [addr,len] at hx
  have sub : m-p.len=(m-(p.len+2))+2 := by omega
  have eq := hy.2
  rw [sub,pow_add,show (2:ℕ)^2=4 by decide,←Nat.div_div_eq_div_mul] at eq
  have le : y.val / 2^(m-(p.len+2)) ≤ x.val / 2^(m-(p.len+2)) := Nat.div_le_div_right order
  refine ⟨by rwa [len],?_⟩
  rw [addr,len]
  omega

end FiveDimensionalNet
end
end ConvexHoles
