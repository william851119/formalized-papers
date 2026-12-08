import ColorfulKK.Classes
import ColorfulKK.EqualityInput

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)
variable (ne : Nonempty (Ω G)) {hr : 3≤r}

theorem weight_pos (E : ExactProperties G (Ordered.law ne) hr) :
    0<(fullWeights G (Ordered.law ne)).mass 0 ∧ (fullWeights G (Ordered.law ne)).mass 0<1 := by
  have castR : (3:ℝ)≤r := by exact_mod_cast hr
  have d : (0:ℝ)<(r:ℝ)-1 := by linarith
  rw [E.first]
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  nlinarith

theorem parts_inhabited {B : Finset V} (h : B∈parts G) : B.Nonempty := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact ⟨_,apex_in_fiber G a⟩

private theorem same_uniform {U : Type*} [Fintype U] {B D : Finset U} (eq : B=D) (b : B.Nonempty) (d : D.Nonempty) : uniform B b=uniform D d := by subst D; rfl

theorem pair_split (E : ExactProperties G (Ordered.law ne) hr) {B : Finset V} (hit : B∈parts G) {x : V} (hx : x∈B) (y : V) :
    let P := Ordered.law ne
    let w := (fullWeights G P).mass 0
    let μ := marginal G ne
    μ.mass x*μ.mass y=w*μ.mass x*(uniform B (parts_inhabited G hit)).mass y+
      (1-w)*(push P (G.pair 0 1)).mass (x,y) := by
  let P : Law (Ω G) := Ordered.law ne
  let μ := marginal G ne
  let w := (fullWeights G P).mass 0
  let X := G.vertex (d:=3) 0
  let Y := G.vertex (d:=3) 1
  obtain ⟨_,a,xa,cell⟩ := on_part G ne E hit hx
  have m := part_probability G ne E hit x hx
  have bpos : (0:ℝ)<B.card := Nat.cast_pos.mpr (card_pos.mpr (parts_inhabited G hit))
  have xpos : 0<μ.mass x := m ▸ div_pos (weight_pos G ne E).1 bpos
  have eq := split_mix_mass G P (a,y)
  rw [E.independent,E.conditional] at eq
  change P.mass a*μ.mass y=w*(P.mass a*(rowLaw P (look G 0) X (look G 0 a)).mass y)+
    (1-w)*(P.mass a*(rowLaw P X Y (X a)).mass y) at eq
  have pa : 0<P.mass a := apex_positive G ne a
  have obs : X a=x := xa
  have row : rowLaw P (look G 0) X (look G 0 a)=uniform B (parts_inhabited G hit) := by
    exact (uniform_extension_row G ne 0 a).trans (same_uniform cell _ _)
  have xp : 0<(push P X).mass x := xpos
  rw [row,obs,rowLaw,dif_pos xp] at eq
  change P.mass a*μ.mass y=w*(P.mass a*(uniform B _).mass y)+
    (1-w)*(P.mass a*((push P (G.pair 0 1)).mass (x,y)/μ.mass x)) at eq
  change μ.mass x*μ.mass y=w*μ.mass x*(uniform B _).mass y+(1-w)*(push P (G.pair 0 1)).mass (x,y)
  field_simp [xpos.ne',pa.ne'] at eq
  linear_combination eq

theorem cross_mass (E : ExactProperties G (Ordered.law ne) hr) {B C : Finset V}
    (b : B∈parts G) (c : C∈parts G) (diff : B≠C) {x y : V} (hx : x∈B) (hy : y∈C) :
    (push (Ordered.law ne) (G.pair 0 1)).mass (x,y)=
      (marginal G ne).mass x*(marginal G ne).mass y/(1-(fullWeights G (Ordered.law ne)).mass 0) := by
  have off : y∉B := fun z=>disjoint_left.mp (parts_disjoint G ne E b c diff) z hy
  have sum := pair_split G ne E b hx y
  simp only [uniform_mass,if_neg off,mul_zero,zero_add] at sum
  rw [eq_div_iff (sub_pos.mpr (weight_pos G ne E).2).ne',mul_comm]
  exact sum.symm

theorem same_mass (E : ExactProperties G (Ordered.law ne) hr) {B : Finset V} (b : B∈parts G)
    {x y : V} (hx : x∈B) (hy : y∈B) : (push (Ordered.law ne) (G.pair 0 1)).mass (x,y)=0 := by
  have eq := pair_split G ne E b hx y
  dsimp only at eq
  rw [uniform_mass,if_pos hy,part_probability G ne E b y hy] at eq
  have wlt := (weight_pos G ne E).2
  rw [div_eq_mul_inv] at eq
  have zero : (1-(fullWeights G (Ordered.law ne)).mass 0)*(push (Ordered.law ne) (G.pair 0 1)).mass (x,y)=0 := by linarith only [eq]
  exact (mul_eq_zero.mp zero).resolve_left (sub_pos.mpr wlt).ne'

end
end ColorfulKK.Triangle
