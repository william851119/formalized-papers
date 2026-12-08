import ColorfulKK.PaletteUniform

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

private theorem exact_tail_weights (i : Fin 2) :
    (tailWeights G P).mass i=exp (nats (tailExtension G P i))/∑j,exp (nats (tailExtension G P j)) :=
  (extension_gain P _ (by decide : 0<1) (tail_disjoint G P)).choose_spec.1 i

theorem split_mix_mass (z : Ω G×V) : (fullMix G P).mass z=
    (fullWeights G P).mass 0*(extension G P 0).mass z+(1-(fullWeights G P).mass 0)*(tailMix G P).mass z := by
  let a := exp (nats (extension G P 0))
  let b := exp (nats (extension G P 1))
  let c := exp (nats (extension G P 2))
  have posA : 0<a := exp_pos _
  have posB : 0<b := exp_pos _
  have posC : 0<c := exp_pos _
  simp only [fullMix,tailMix,mixture_mass,full_weights,exact_tail_weights,Fin.sum_univ_three,Fin.sum_univ_two]
  change a/(a+b+c)*_+b/(a+b+c)*_+c/(a+b+c)*_=a/(a+b+c)*_+(1-a/(a+b+c))*(b/(b+c)*_+c/(b+c)*_)
  change a/(a+b+c)*_+b/(a+b+c)*(extension G P 1).mass z+c/(a+b+c)*(extension G P 2).mass z=
    a/(a+b+c)*_+(1-a/(a+b+c))*(b/(b+c)*(extension G P 1).mass z+c/(b+c)*(extension G P 2).mass z)
  field_simp
  ring

variable {P} {hr : 3≤r}

theorem first_row_constant (E : ExactProperties G P hr) {a b : Ω G} (vertex : G.vertex 0 a=G.vertex 0 b)
    (ha : 0<P.mass a) (hb : 0<P.mass b) :
    rowLaw P (look G 0) (G.vertex 0) (look G 0 a) = rowLaw P (look G 0) (G.vertex 0) (look G 0 b) := by
  have posR : (0:ℝ)<(r:ℝ)-1 := by
    have : (3:ℝ)≤r := by exact_mod_cast hr
    linarith
  have pos : 0<(fullWeights G P).mass 0 := E.first ▸ by positivity
  apply Law.ext_mass
  intro v
  let Z := (push P (G.vertex 0)).mass v
  let W := (fullWeights G P).mass 0
  let K := rowLaw P (G.vertex 0) (G.vertex 1)
  let U := rowLaw P (look G 0) (G.vertex 0)
  have term (x : Ω G) (xp : 0<P.mass x) :
      Z=W*(U (look G 0 x)).mass v+(1-W)*(K (G.vertex 0 x)).mass v := by
    have sum := split_mix_mass G P (x,v)
    rw [E.independent,E.conditional] at sum
    change P.mass x*Z=W*(P.mass x*(U (look G 0 x)).mass v)+(1-W)*(P.mass x*(K (G.vertex 0 x)).mass v) at sum
    apply mul_left_cancel₀ xp.ne'
    linear_combination sum
  have left := term a ha
  have right := term b hb
  rw [vertex] at left
  apply mul_left_cancel₀ pos.ne'
  change W*_=W*_
  linarith

def marginal (ne : Nonempty (Ω G)) := push (Ordered.law ne) (G.vertex 0)

theorem apex_positive (ne : Nonempty (Ω G)) (a : Ω G) : 0<(Ordered.law ne).mass a := by
  rw [Ordered.law_mass]; exact inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ne))

theorem uniform_support {X : Type*} [Fintype X] (S : Finset X) (ne : S.Nonempty) :
    support (uniform S ne)=S := by
  ext x
  simp only [mem_support,uniform_mass]
  by_cases h : x∈S <;> simp [h,card_pos.mpr ne]

theorem first_fiber_constant (ne : Nonempty (Ω G)) (E : ExactProperties G (Ordered.law ne) hr)
    {a b : Ω G} (vertex : G.vertex 0 a=G.vertex 0 b) : fiber G 0 a=fiber G 0 b := by
  have eq := first_row_constant G E vertex (apex_positive G ne a) (apex_positive G ne b)
  rw [uniform_extension_row,uniform_extension_row] at eq
  simpa only [uniform_support] using congrArg support eq

/-- At every point of one extension fiber the other two extension laws
vanish, so independence identifies the entire vertex marginal there. -/
theorem marginal_on_fiber (ne : Nonempty (Ω G)) (E : ExactProperties G (Ordered.law ne) hr)
    (a : Ω G) (i : Fin 3) {v : V} (hv : v∈fiber G i a) :
    (marginal G ne).mass v=(fullWeights G (Ordered.law ne)).mass i/((fiber G i a).card:ℝ) := by
  let P := Ordered.law ne
  let w := fullWeights G P
  have xp := apex_positive G ne a
  have eq := congrArg (fun L=>L.mass (a,v)) E.independent
  change (mixture w (extension G P)).mass (a,v)=P.mass a*(marginal G ne).mass v at eq
  rw [mixture_mass,sum_eq_single i] at eq
  · change w.mass i*(P.mass a*(rowLaw (Ordered.law ne) _ _ _).mass v)=_ at eq
    rw [uniform_extension_row,uniform_mass,if_pos hv] at eq
    apply mul_left_cancel₀ xp.ne'
    change P.mass a*(marginal G ne).mass v=P.mass a*(w.mass i/_)
    rw [div_eq_mul_inv]; linarith only [eq]
  · intro j _ diff
    have off : v∉fiber G j a := fun h=>diff
      (candidate_unique G j i a v ((mem_fiber ..).mp h) ((mem_fiber ..).mp hv))
    change _*(P.mass a*(rowLaw (Ordered.law ne) _ _ _).mass v)=0
    rw [uniform_extension_row,uniform_mass,if_neg off]; ring
  · simp

end
end ColorfulKK.Triangle
