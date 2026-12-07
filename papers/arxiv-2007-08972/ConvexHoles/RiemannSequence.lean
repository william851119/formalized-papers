import ConvexHoles.MixedDigital
import ConvexHoles.PoleFlag

namespace ConvexHoles
open Finset Module Submodule Set
noncomputable section

variable {s : ℕ} {κ : Fin s → Type*} [∀ i,Field (κ i)] [∀ i,Algebra BitField (κ i)]
variable {V : Type*} [AddCommGroup V] [Module BitField V]

/-- Simultaneous local coefficient evaluation at the selected places. -/
def localJetMap (c : (i : Fin s) → ℕ → V →ₗ[BitField] κ i) (a : Fin s → ℕ) :
    V →ₗ[BitField] ResidueJets κ a :=
  LinearMap.pi fun i => LinearMap.pi fun r => c i r.val

private theorem residueJets_finrank (e a : Fin s → ℕ)
    (b : ∀ i, κ i ≃ₗ[BitField] (Fin (e i) → BitField)) :
    finrank BitField (ResidueJets κ a)=∑ i,a i*e i := by
  letI (i : Fin s) : FiniteDimensional BitField (κ i) := (b i).symm.finiteDimensional
  change finrank BitField ((i : Fin s) → Fin (a i) → κ i)=_
  rw [Module.finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  simp only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [(b i).finrank_eq,Module.finrank_fin_fun]
  rfl

private theorem complete_residue_weight {e : Fin s → ℕ} (he : ∀ i,0<e i)
    {g m : ℕ} (hs : 2≤s) (hm : g+∑ i,(e i-1)<m) :
    m+g ≤ ∑ i,(m/e i)*e i := by
  have each (i : Fin s) : m≤(m/e i)*e i+(e i-1) := by
    have low := Nat.mod_lt m (he i)
    have eqn := Nat.mod_add_div m (e i)
    rw [Nat.mul_comm (e i)] at eqn
    omega
  have total := Finset.sum_le_sum (s:=(univ : Finset (Fin s))) (fun i _ => each i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib] at total
  have two := Nat.mul_le_mul_right m hs
  omega

/-- Extract one binary sequence from the one-pole Riemann–Roch filtration.
Here W(N) consists of functions with pole divisor at most N Q. Its jets'
kernel is the space for N Q−∑ aᵢ Pᵢ. The two dimensional hypotheses
are precisely the nonspecial and the negative-degree Riemann–Roch
formulas for these divisors. -/
theorem sequence_from_riemann_spaces (e : Fin s → ℕ) (he : ∀ i,0<e i)
    (b : ∀ i,κ i ≃ₗ[BitField] (Fin (e i) → BitField))
    (c : (i : Fin s) → ℕ → V →ₗ[BitField] κ i)
    (W : ℕ → Submodule BitField V) [∀ N,FiniteDimensional BitField (W N)]
    (mono : Monotone W) (g : ℕ) (hs : 2≤s)
    (nonspecial : ∀ N a,2*g+(∑ i,a i*e i)≤N+1 →
      finrank BitField ((localJetMap c a).domRestrict (W N)).ker = N+1-g-(∑ i,a i*e i))
    (negative : ∀ N a,N<(∑ i,a i*e i) → ((localJetMap c a).domRestrict (W N)).ker=⊥) :
    ∃ X : BinaryExpansion s,ExactSequence X (g+∑ i,(e i-1)) := by
  let t := g+∑ i,(e i-1)
  let F (m : ℕ) := W (m+g-1)
  have rank (m : ℕ) (hm : g+1≤m) : finrank BitField (F m)=m := by
    have zero := nonspecial (m+g-1) (fun _ => 0) (by simp; omega)
    have ker : ((localJetMap c (fun _ => 0)).domRestrict (W (m+g-1))).ker=⊤ := by
      apply LinearMap.ker_eq_top.mpr
      ext x i r
      exact r.elim0
    rw [ker,finrank_top] at zero
    simp at zero
    dsimp [F]
    omega
  obtain ⟨u,basis⟩ := exists_pole_flag_basis F (fun a b le => mono (by omega)) (g+1) rank
  let f (j : ℕ) (i : Fin s) : PowerSeries (κ i) := PowerSeries.mk fun r => c i r (u j)
  have rows (a : Fin s → ℕ) : residueRows f a=localJetMap c a ∘ u := by
    funext j i r
    simp [residueRows,f,localJetMap]
  refine ⟨_,mixed_digital_sequence e he b f (g:=g) (t:=t) le_rfl ?_ ?_⟩
  · intro m hm a weight
    have large : g+1≤m := by dsimp [t] at hm; omega
    obtain ⟨_,sp⟩ := basis m large
    let E := (localJetMap c a).domRestrict (F m)
    letI (i : Fin s) : FiniteDimensional BitField (κ i) := (b i).symm.finiteDimensional
    have dim := E.finrank_range_add_finrank_ker
    have rk := nonspecial (m+g-1) a (by omega)
    change finrank BitField E.ker=_ at rk
    rw [rk,rank m large] at dim
    have onto : E.range=⊤ := Submodule.eq_top_of_finrank_eq (by rw [residueJets_finrank e a b]; omega)
    rw [rows,Set.image_comp,←Submodule.map_span,sp,←LinearMap.range_domRestrict]
    exact onto
  · intro m hm
    have large : g+1≤m := by dsimp [t] at hm; omega
    obtain ⟨li,sp⟩ := basis m large
    let a : Fin s → ℕ := fun i => m/e i
    let w : Fin m → F m := fun j => ⟨u j,by rw [←sp]; exact subset_span ⟨j,j.isLt,rfl⟩⟩
    have ind : LinearIndependent BitField w := LinearIndependent.of_comp (F m).subtype li
    have wgt := complete_residue_weight he hs hm
    have ker := negative (m+g-1) a (by dsimp [a]; omega)
    rw [rows]
    exact ind.map' ((localJetMap c a).domRestrict (F m)) ker

end
end ConvexHoles
