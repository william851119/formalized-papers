import ColorfulKK.PlaneSharpness

namespace ColorfulKK
open Finset Real
open scoped Classical
noncomputable section

/-- The edge counts of the sharp balanced blowups are unbounded. -/
theorem plane_sharp_unbounded {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)
    (h : G.PlaneColoring) (N : ℕ) :
    ∃ b : ℕ, let H := Clique.blowup G b
      N≤(H.cliques 2).card ∧ ((H.cliques 3).card:ℝ)=sqrt (2*((r:ℝ)-2)/(9*r))*((H.cliques 2).card:ℝ)^(3/2:ℝ) := by
  have room : 1<(r-1)^2 := one_lt_pow₀ (by have := h.colors; omega) (by decide)
  have nonzero : 0<(G.cliques 2).card := by
    have cnt := h.edge_triangle_counts.1
    have positive := Nat.mul_pos (Nat.zero_lt_of_lt room) (Nat.sub_pos_of_lt room)
    omega
  exact ⟨N+1,by
    dsimp only
    refine ⟨?_,plane_sharp G h (N+1)⟩
    rw [Clique.blowup_count]
    calc
      N ≤ (N+1)^2 := by nlinarith
      _ ≤ (G.cliques 2).card*(N+1)^2 := Nat.le_mul_of_pos_left _ nonzero⟩

/-- Every positive power of a prime supplies the finite-field construction
at exactly that order. The ambient vertex and color counts are explicit. -/
theorem prime_power_sharp (p e : ℕ) [Fact p.Prime] (he : 0<e) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Graph V (p^e+1)),
      N≤(G.cliques 2).card ∧ ((G.cliques 3).card:ℝ)=
        sqrt (2*(((p^e:ℕ):ℝ)-1)/(9*(((p^e:ℕ):ℝ)+1)))*((G.cliques 2).card:ℝ)^(3/2:ℝ) := by
  let K := GaloisField p e
  letI : Fintype K := Fintype.ofFinite K
  have size : Fintype.card K=p^e := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card p e he.ne'
  obtain ⟨b,nb,sharp⟩ := plane_sharp_unbounded (FieldPlane.graph K) (FieldPlane.planeColoring K) N
  let H := Clique.blowup (FieldPlane.graph K) b
  have conv {r : ℕ} (eq : r=p^e+1) (G : Graph ((K×K)×Fin b) r) (lo : N≤(G.cliques 2).card)
      (h : ((G.cliques 3).card:ℝ)=sqrt (2*((r:ℝ)-2)/(9*(r:ℝ)))*((G.cliques 2).card:ℝ)^(3/2:ℝ)) :
      ∃ G' : Graph ((K×K)×Fin b) (p^e+1), N≤(G'.cliques 2).card ∧ ((G'.cliques 3).card:ℝ)=
        sqrt (2*(((p^e:ℕ):ℝ)-1)/(9*(((p^e:ℕ):ℝ)+1)))*((G'.cliques 2).card:ℝ)^(3/2:ℝ) := by
    subst r
    refine ⟨G,lo,?_⟩
    simpa only [Nat.cast_add_one,show (((p^e:ℕ):ℝ)+1)-2=((p^e:ℕ):ℝ)-1 by ring] using h
  obtain ⟨G',hG⟩ := conv (congrArg (·+1) size) H nb sharp
  exact ⟨_,inferInstance,inferInstance,G',hG⟩

end
end ColorfulKK
