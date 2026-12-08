import KKEntropy.HigherLink
import KKEntropy.HigherHolder
import KKEntropy.Monotone
import KKEntropy.RainbowMain
import KKEntropy.RainbowTriangles

namespace KKEntropy.Higher
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The inductive constant displayed before Theorem 3.4. -/
def linkConstant (d : ℕ) : ℝ := (1/2:ℝ) * ∏ i∈range d, (i:ℝ)^i

theorem linkConstant_succ (m : ℕ) : linkConstant (m+1)=linkConstant m*(m:ℝ)^m := by
  rw [linkConstant,linkConstant,prod_range_succ,mul_assoc]

theorem link_step {m : ℕ} (hm : 0<m) {K : ℝ} (Kpos : 0≤K)
    (ind : ∀ D : Coloring V m,
      ((cliques D).card:ℝ)^(m-1) ≤ K*∏ i : Fin m, ((edges D i).card:ℝ))
    (C : Coloring V (m+1)) :
    ((cliques C).card:ℝ)^m ≤ (K*(m:ℝ)^m)*∏ i : Fin (m+1), ((edges C i).card:ℝ) := by
  let T (v : V) : ℝ := (rootedAt C v).card
  let L (v : V) (i : Fin m) : ℝ := (edges (link C v) i).card
  let lastC : ℝ := (edges C (Fin.last m)).card
  have localBound (v : V) : (T v)^m ≤ (K*lastC)*∏ i,L v i := by
    obtain ⟨h1,h2⟩ := rooted_link_bounds C v
    have a : (T v)^(m-1) ≤ ((cliques (link C v)).card:ℝ)^(m-1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h1) _
    have upper := mul_le_mul (a.trans (ind (link C v))) (Nat.cast_le.mpr h2)
      (Nat.cast_nonneg _) (mul_nonneg Kpos (prod_nonneg fun i _ => Nat.cast_nonneg _))
    have split := pow_succ (T v) (m-1)
    rw [show m-1+1=m by omega] at split
    rw [split]; exact upper.trans_eq (by dsimp [L,lastC]; ring)
  have global := sum_local_powers hm T L (K*lastC) (fun v => Nat.cast_nonneg _)
    (fun v i => Nat.cast_nonneg _) (mul_nonneg Kpos (Nat.cast_nonneg _)) localBound
  have sumT : ∑ v,T v=((cliques C).card:ℝ) := by dsimp [T]; exact_mod_cast sum_root_counts C
  have sumL (i : Fin m) : ∑v,L v i = (m:ℝ)*(edges C i.castSucc).card := by
    dsimp [L]
    exact_mod_cast link_edge_sum C i
  simp only [sumT,sumL,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at global
  rw [Fin.prod_univ_castSucc]
  exact global.trans_eq (by dsimp [lastC]; ring)

theorem link_count (d : ℕ) (hd : 3≤d) : ∀ C : Coloring V d,
    ((cliques C).card:ℝ)^(d-1) ≤ linkConstant d*∏ i : Fin d,((edges C i).card:ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro C
    have sets : cliques C=Rainbow.triangles C := by ext S; rw [mem_cliques,Rainbow.mem_triangles_iff_faces]
    have counts := (Nat.cast_le (α := ℝ)).mpr (Rainbow.theorem1_1 C)
    rw [sets]
    norm_num [linkConstant,prod_range_succ,Fin.prod_univ_succ,Nat.cast_mul,Nat.cast_pow] at counts ⊢
    change _ ≤ 2*((Rainbow.edges C 0).card*(((Rainbow.edges C 1).card:ℝ)*(Rainbow.edges C 2).card))
    exact counts.trans_eq (by ring)
  | succ m hm ih =>
    intro C
    have nonneg : 0≤linkConstant m := by unfold linkConstant; positivity
    simpa only [linkConstant_succ,Nat.add_one_sub_one] using link_step (by omega) nonneg ih C

theorem κ_link_bound {d : ℕ} (hd : 3≤d) : κ d ≤ linkConstant d := by
  apply csSup_le ⟨1,one_mem_ratios d⟩
  rintro r ⟨V,inst,dec,C,hn,rfl⟩
  apply (div_le_iff₀ (prod_pos (fun i _ => Nat.cast_pos.mpr (card_pos.mpr (hn i))))).mpr
  exact link_count d hd C

theorem factorial_lt_linkConstant {d : ℕ} (hd : 4≤d) : (d.factorial:ℝ)<linkConstant d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [linkConstant,prod_range_succ,Nat.factorial]
  | succ m hm ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,linkConstant_succ,mul_comm (linkConstant m)]
    have a : (m:ℝ)^2≤(m:ℝ)^m := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1≤m)) (by omega)
    have b : ((m+1:ℕ):ℝ)≤(m:ℝ)^m := by
      push_cast
      have high : (4:ℝ)≤m := by exact_mod_cast hm
      nlinarith [sq_nonneg ((m:ℝ)-2)]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos b ih (Nat.cast_nonneg _) (by positivity)

end
end KKEntropy.Higher
