import KKEntropy.PartialShadow
import ColorfulKK.Basic

namespace ColorfulKK.Hypergraph
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple 3-uniform hypergraph with an optional color on each triple. -/
abbrev Coloring (V : Type*) := Finset V → Option (Fin 4)

def edges (c : Coloring V) := ((univ : Finset V).powersetCard 3).filter (fun e=>(c e).isSome)
def tetrahedra (c : Coloring V) := ((univ : Finset V).powersetCard 4).filter fun s=>
  s.powersetCard 3⊆edges c ∧ Set.InjOn c (s.powersetCard 3 : Set (Finset V))

/-- Apply the entropy shadow bound to the four triples in every counted tetrahedron. -/
theorem tetrahedron_entropy_bound (c : Coloring V) :
    32*(tetrahedra c).card^3≤3*(edges c).card^4 := by
  by_cases live : (tetrahedra c).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp live]
  have sz {D : Finset V} (h : D∈tetrahedra c) : D.card=4 := (mem_powersetCard.mp (mem_filter.mp h).1).2
  have sz3 {D : Finset V} (h : D∈edges c) : D.card=3 := (mem_powersetCard.mp (mem_filter.mp h).1).2
  have inc : KKEntropy.Questions.PartialShadow (tetrahedra c) (edges c) 4 := by
    intro D h
    have sub : D.powersetCard 3⊆(edges c).filter (fun E=>E⊆D) :=
      fun E e=>mem_filter.mpr ⟨(mem_filter.mp h).2.1 e,(mem_powersetCard.mp e).1⟩
    have bound := card_le_card sub
    rw [card_powersetCard,sz h] at bound
    exact bound
  have bound := KKEntropy.Questions.partial_shadow_shearer (k:=0) (d:=4) (by decide)
    (fun s h=>sz h) (fun e h=>sz3 h) inc live
  norm_num [Nat.factorial,mul_pow] at bound
  omega

/-- The cube of the bound printed on p. 40, and its strict form as soon as
there is a hyperedge. -/
theorem section7_5 (c : Coloring V) :
    16*(tetrahedra c).card^3≤5*(edges c).card^4 ∧
      (0<(edges c).card → 16*(tetrahedra c).card^3<5*(edges c).card^4) := by
  have h := tetrahedron_entropy_bound c
  refine ⟨by omega,?_⟩
  intro p
  have hp := Nat.pow_pos p (n:=4)
  omega

theorem section7_5_root (c : Coloring V) :
    ((tetrahedra c).card:ℝ)≤(5/16*((edges c).card:ℝ)^4)^(1/3:ℝ) ∧
    (0<(edges c).card → ((tetrahedra c).card:ℝ)<(5/16*((edges c).card:ℝ)^4)^(1/3:ℝ)) := by
  let T : ℝ := (tetrahedra c).card
  let m : ℝ := (edges c).card
  have nt : 0≤T := Nat.cast_nonneg _
  have root : (T^3)^(1/3:ℝ)=T := by rw [←rpow_natCast_mul nt]; norm_num
  have a : 16*T^3≤5*m^4 := by dsimp only [T,m]; exact_mod_cast (section7_5 c).1
  change T≤(5/16*m^4)^(1/3:ℝ) ∧ _
  constructor
  · rw [←root]; exact rpow_le_rpow (pow_nonneg nt _) (by linarith only [a]) (by norm_num)
  · intro mp
    have b : 16*T^3<5*m^4 := by dsimp only [T,m]; exact_mod_cast (section7_5 c).2 mp
    change T<(5/16*m^4)^(1/3:ℝ)
    rw [←root]; exact rpow_lt_rpow (pow_nonneg nt _) (by linarith only [b]) (by norm_num)

end
end ColorfulKK.Hypergraph
