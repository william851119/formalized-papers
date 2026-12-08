import ColorfulKK.EntropyDeficit

namespace ColorfulKK.Structure
open Real
noncomputable section

/-- Scalar data from the chain rule and the two entropy bounds in Section 4.
u and v denote the single-color and two-color conditional entropies. -/
structure Profile (q : ℝ) where
  h1 : ℝ
  h2 : ℝ
  h3 : ℝ
  u : ℝ
  v : ℝ
  one_upper : u≤log (q+1)
  pair_upper : v≤log (q*(q+1))
  claim43 : h3≤h1+log (q/(q+1))
  claim44 : h3≤h2+log ((q+1)/(q+2))
  mixture_bound : h3+log (1+exp (-u)+exp (-v))≤h1

namespace Profile
variable {q : ℝ} (p : Profile q)

def deficit := p.h1+p.h2+log (q/(q+2))-2*p.h3

private theorem split_log (hq : 1≤q) : log (q/(q+2))=log (q/(q+1))+log ((q+1)/(q+2)) := by
  have hp : 0<q := by linarith
  rw [←log_mul (by positivity : q/(q+1)≠0) (by positivity : (q+1)/(q+2)≠0)]
  congr 1; field_simp

theorem lower (hq : 1≤q) :
    p.h1+log (q/(q+1))-p.deficit≤p.h3 ∧ p.h2+log ((q+1)/(q+2))-p.deficit≤p.h3 := by
  unfold deficit; rw [split_log hq]
  constructor <;> linarith [p.claim43,p.claim44]

theorem nonnegative (hq : 1≤q) : 0≤p.deficit := by
  unfold deficit; rw [split_log hq]; linarith [p.claim43,p.claim44]

def weights (hq : 1≤q) : Weights q p.deficit where
  single := exp (-p.u)
  smallPair := exp (-p.v)
  small_lower := by
    have hp : 0<q := by linarith
    rw [exp_neg,one_div,←exp_log (by positivity : 0<q*(q+1))]
    apply inv_anti₀ (exp_pos _) (exp_le_exp.mpr p.pair_upper)
  single_lower := by
    have hp : 0<q := by linarith
    rw [exp_neg,one_div,←exp_log (by positivity : 0<q+1)]
    exact inv_anti₀ (exp_pos _) (exp_le_exp.mpr p.one_upper)
  excess := by
    have hp : 0<q := by linarith
    rw [log_div (by positivity) (by positivity)]
    have cancel : log ((q+1)/q) = -log (q/(q+1)) := by
      rw [←log_inv]; congr 1; field_simp
    rw [cancel]
    linarith [(p.lower hq).1,p.mixture_bound]

/-- Parts (a) and (b) of Lemma 6.5, in natural logarithms. -/
theorem mixtures (hq : 1≤q) :
    p.h1-p.deficit≤p.h3+log (1+exp (-p.u)+exp (-p.v)) ∧
    p.h2-p.deficit≤p.h3+log (1+exp (-p.u)) := by
  have hp : 0<q := by linarith
  let w := p.weights hq
  have one : 1/(q+1)≤exp (-p.u) := w.single_lower
  have two : 1/(q*(q+1))≤exp (-p.v) := w.small_lower
  have ref := Weights.reference hq
  have low := p.lower hq
  constructor
  · have hi := log_le_log (by positivity : 0<(q+1)/q)
      (show (q+1)/q≤1+exp (-p.u)+exp (-p.v) by linarith)
    have cancel : log ((q+1)/q) = -log (q/(q+1)) := by
      rw [←log_inv]; congr 1; field_simp
    rw [cancel] at hi
    linarith [low.1]
  · have id : (q+2)/(q+1)=1+1/(q+1) := by field_simp; ring
    have hi := log_le_log (by positivity : 0<(q+2)/(q+1))
      (show (q+2)/(q+1)≤1+exp (-p.u) by linarith)
    have cancel : log ((q+2)/(q+1)) = -log ((q+1)/(q+2)) := by
      rw [←log_inv]; congr 1; field_simp
    rw [cancel] at hi
    linarith [low.2]

/-- Parts (d) and (e). The color entropy losses are bounded by explicit
multiples of r² times the entropy deficit. -/
theorem palette (hq : 1≤q) (small : p.deficit≤1/2) :
    log q-4*q*(q+1)*p.deficit≤p.v-p.u ∧
    log (q*(q+1))-4*q*(q+1)*p.deficit≤p.v := by
  have hp : 0<q := by linarith
  have b := ((p.weights hq).log_errors hq (p.nonnegative hq) small).2
  change log (exp (-p.v))+_≤_ at b
  rw [log_exp] at b
  refine ⟨?_,by linarith⟩
  rw [log_mul hp.ne' (by positivity)] at b
  linarith [p.one_upper]

/-- Parts (f) and (g), after the two-term disjoint-color mixture. -/
theorem marginal_color (hq : 1≤q) (small : p.deficit≤1/2) (color : ℝ)
    (mix : log (exp p.u+1)≤color) :
    log (q+2)-4*(q+1)*p.deficit≤color ∧
    p.h2-color-(4*(q+1)+1)*p.deficit≤p.h3-p.u := by
  have hp : 0<q := by linarith
  have a := ((p.weights hq).log_errors hq (p.nonnegative hq) small).1
  change log (exp (-p.u))+_≤_ at a
  rw [log_exp] at a
  have epos := exp_pos p.u
  have upper : exp p.u≤q+1 := (exp_le_exp.mpr p.one_upper).trans_eq (exp_log (by positivity))
  have ratio : (q+2)/(exp p.u+1)≤(q+1)/exp p.u := by
    rw [div_le_div_iff₀ (by positivity) epos]; nlinarith
  have gain := log_le_log (by positivity : 0<(q+2)/(exp p.u+1)) ratio
  rw [log_div (by positivity) (by positivity),log_div (by positivity) epos.ne',log_exp] at gain
  have f : log (q+2)-4*(q+1)*p.deficit≤color := by linarith
  have low := (p.lower hq).2
  rw [log_div (by positivity) (by positivity)] at low
  exact ⟨f,by linarith [p.one_upper]⟩

end Profile
end
end ColorfulKK.Structure
