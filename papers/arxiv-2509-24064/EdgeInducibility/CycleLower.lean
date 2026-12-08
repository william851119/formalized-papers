import EdgeInducibility.GeneralBounds
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace EdgeInducibility.Cycle
open SimpleGraph Finset Real
open scoped Classical
noncomputable section

private theorem next_adj {n : ℕ} (i : Fin (n+3)) : (cycleGraph (n+3)).Adj i (i+1) :=
  cycleGraph_adj.mpr (Or.inr (by abel))

private theorem half_number (n : ℕ) : fractionalNumber (cycleGraph (n+3))=((n+3:ℕ):ℝ)/2 := by
  let G := cycleGraph (n+3)
  obtain ⟨x,hx,attains⟩ := fractional_attained G
  apply le_antisymm
  · have sum := sum_le_sum (s:=univ) (fun i _ => hx.2 i (i+1) (next_adj i))
    have shift : (∑ i,x (i+1))=∑ i,x i := Equiv.sum_comp (Equiv.addRight (1:Fin (n+3))) x
    simp only [sum_add_distrib,shift,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
    rw [←attains]
    linarith
  · have h : FractionalIndependent G (fun _ => (1/2:ℝ)) :=
      ⟨fun _ => by norm_num,fun _ _ _ => by norm_num⟩
    have lower := fractional_sum_le G _ h
    simpa [G,div_eq_mul_inv] using lower

private def shift (n : ℕ) (s : Fin (n+3)) : cycleGraph (n+3) ≃g cycleGraph (n+3) where
  toEquiv := Equiv.addLeft s
  map_rel_iff' := by
    intro i j
    change (cycleGraph (n+3)).Adj (s+i) (s+j) ↔ _
    simp [cycleGraph_adj,add_sub_add_left_eq_sub]

private def flip (n : ℕ) (s : Fin (n+3)) : cycleGraph (n+3) ≃g cycleGraph (n+3) where
  toFun i := s-i
  invFun i := s-i
  left_inv i := sub_sub_cancel s i
  right_inv i := sub_sub_cancel s i
  map_rel_iff' := by
    intro i j
    change (cycleGraph (n+3)).Adj (s-i) (s-j) ↔ _
    simp [cycleGraph_adj,sub_sub_sub_cancel_left,or_comm]

private theorem distinct (n : ℕ) (s t : Fin (n+3)) : shift n s ≠ flip n t := by
  intro eq
  have z := congrArg (fun f : cycleGraph (n+3) ≃g _ => f 0) eq
  change s+0=t-0 at z
  simp only [add_zero,sub_zero] at z
  subst t
  have one := congrArg (fun f : cycleGraph (n+3) ≃g _ => f 1) eq
  change s+1=s-1 at one
  have zero : (1:Fin (n+3))+1=0 := by
    have add := congrArg (fun x : Fin (n+3) => x+(1-s)) one
    convert add using 1 <;> abel
  exact (show (1:Fin (n+3))+1≠0 from ne_of_beq_false rfl) zero

private theorem automorphisms (n : ℕ) : 2*(n+3) ≤ aut (cycleGraph (n+3)) := by
  let encode : Fin (n+3) ⊕ Fin (n+3) → (cycleGraph (n+3) ≃g cycleGraph (n+3)) :=
    Sum.elim (shift n) (flip n)
  have inj : Function.Injective encode := by
    rintro (s|s) (t|t) eq
    · have z := congrArg (fun f : cycleGraph (n+3) ≃g _ => f 0) eq
      change s+0=t+0 at z
      exact congrArg Sum.inl (by simpa using z)
    · exact (distinct n s t eq).elim
    · exact (distinct n t s eq.symm).elim
    · have z := congrArg (fun f : cycleGraph (n+3) ≃g _ => f 0) eq
      change s-0=t-0 at z
      exact congrArg Sum.inr (by simpa using z)
  simpa [aut,Fintype.card_sum,two_mul] using Fintype.card_le_of_injective encode inj

/-- The balanced-blowup lower bound preceding Conjecture 1.7. -/
theorem cycle_lower (k : ℕ) (hk : 3≤k) :
    2*(k:ℝ)/(2*(k:ℝ))^((k:ℝ)/2) ≤ edgeInducibility (cycleGraph k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  let G := cycleGraph (n+3)
  have sum := G.sum_degrees_eq_twice_card_edges
  simp only [G,cycleGraph_degree_three_le,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have edges : G.edgeFinset.card=n+3 := by dsimp [G] at *; omega
  let base : Fintype G.edgeSet := inferInstance
  have base_edges : (@SimpleGraph.edgeFinset _ G base).card=n+3 := edges
  have size (inst : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset _ G inst).card=n+3 := by
    rw [Subsingleton.elim inst base]
    exact base_edges
  have lower := (corollary2_9 G (fun i => ⟨i+1,next_adj i⟩)).1
  have frac : fractionalNumber G=((n+3:ℕ):ℝ)/2 := half_number n
  simp only [size,frac] at lower
  apply le_trans _ lower
  apply div_le_div_of_nonneg_right _ (rpow_nonneg (by positivity) _)
  exact_mod_cast automorphisms n

/-- The exact cycle values proposed in the paper. -/
def conjecture1_7 : Prop :=
  ∀ k : ℕ, 4≤k → edgeInducibility (cycleGraph k)=2*(k:ℝ)/(2*(k:ℝ))^((k:ℝ)/2)

end
end EdgeInducibility.Cycle
