import HypergraphJoints.ConeBlowup
import HypergraphJoints.ConePadding
import HypergraphJoints.ConeCover

namespace HypergraphJoints.Cone
open Finset Real
open scoped Classical
noncomputable section
variable {d : ℕ} {H : Finset (Finset (Fin d))}

/-- Class sizes from the dual fractional weights. Rounding down costs at
most a factor two per vertex and respects the host's edge budget. -/
theorem rounded_sizes {x : Fin d→ℝ} (dual : Dual H x) {z : ℝ} (hz : 1≤z) :
    ∃a : Fin d→ℕ, ((∑e∈H,∏j∈e,a j : ℕ):ℝ) ≤ H.card*z ∧
      z^(∑j,x j)/(2:ℝ)^d ≤ (∏j,a j : ℕ) := by
  let a := fun j=>⌊z^(x j)⌋₊
  have pos : 0<z := zero_lt_one.trans_le hz
  have high (j : Fin d) : (a j:ℝ)≤z^(x j) := Nat.floor_le (rpow_nonneg pos.le _)
  have low (j : Fin d) : z^(x j)/2 ≤ (a j:ℝ) := by
    have one : 1≤a j := (Nat.one_le_floor_iff _).mpr (one_le_rpow hz (dual.nonneg j))
    have large : (1:ℝ)≤a j := by exact_mod_cast one
    have lt := Nat.lt_floor_add_one (z^(x j))
    change z^(x j)<(a j:ℝ)+1 at lt
    linarith
  refine ⟨a,?_,?_⟩
  · push_cast
    calc
      _ ≤ ∑e∈H,z := by
        apply sum_le_sum
        intro e he
        calc
          _ ≤ ∏j∈e,z^(x j) := prod_le_prod (fun j _=>Nat.cast_nonneg _) (fun j _=>high j)
          _ = z^(∑j∈e,x j) := (rpow_sum_of_pos pos x e).symm
          _ ≤ z := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hz (dual.edge e he)
      _ = _ := by simp
  · push_cast
    calc
      _ = ∏j,z^(x j)/2 := by rw [prod_div_distrib,←rpow_sum_of_pos pos]; simp
      _ ≤ _ := prod_le_prod (fun _ _=>by positivity) (fun j _=>low j)

/-- The Friedgut–Kahn lower construction for every sufficiently large
exact edge budget. Its multiplicative constant depends only on H and x. -/
theorem lower_of_dual {x : Fin d→ℝ} (dual : Dual H x) (live : H.Nonempty) :
    ∃c:ℝ, 0<c ∧ ∀n≥H.card, ∃(V : Type) (inst : Fintype V) (G : Finset (Finset V)),
      G.card=n ∧ c*(n:ℝ)^(∑j,x j)≤(@supports d V inst H 0 G).card := by
  let p := ∑j,x j
  have positive : (0:ℝ)<H.card := Nat.cast_pos.mpr (card_pos.mpr live)
  refine ⟨1/((H.card:ℝ)^p*2^d),by positivity,?_⟩
  intro n hn
  let z := (n:ℝ)/H.card
  have one : 1≤z := (one_le_div positive).mpr (by exact_mod_cast hn)
  obtain ⟨a,budget,many⟩:=rounded_sizes dual one
  have budget' : (blowEdges a H).card≤n := by
    apply (blowEdges_card_le a H).trans
    apply Nat.cast_le (α:=ℝ) |>.mp
    calc
      _ ≤ (H.card:ℝ)*z := budget
      _ = (n:ℝ) := by dsimp [z]; field_simp
  obtain ⟨G,size,keep⟩:=pad_host H 0 n (blowEdges a H) budget'
  refine ⟨_,inferInstance,G,size,?_⟩
  calc
    _ = z^p/(2:ℝ)^d := by
      dsimp [z]
      rw [div_rpow (Nat.cast_nonneg _) positive.le]
      ring
    _ ≤ _ := many
    _ ≤ _ := Nat.cast_le.mpr ((blowEdges_supports a H).trans keep)

end
end HypergraphJoints.Cone
