import KKEntropy.RainbowSample
import KKEntropy.RainbowLocal

namespace KKEntropy.Rainbow
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def mean (P : Law V) (f : V→ℝ) := ∑ v,P.mass v*f v

theorem red_nonempty (C : Coloring V) (ne : 0<(triangles C).card) : 0<(edges C 0).card := by
  obtain ⟨X,hX⟩ := card_pos.mp ne
  obtain ⟨x,_,hz⟩ := mem_biUnion.mp hX
  obtain ⟨e,he,_⟩ := mem_image.mp hz
  exact card_pos.mpr ⟨e,red_at_sub C x he⟩

/-- Probabilities conditional on the root v, from the uniform independent
red-edge draw and the independent green and blue neighbor draws. -/
def edgeProb (C : Coloring V) (v : V) : ℝ := (rooted C v:ℝ)/(edges C 0).card
def crossProb (C : Coloring V) (v : V) : ℝ :=
  (rooted C v:ℝ)/((neighbors C 1 v).card*(neighbors C 2 v).card)

theorem uniform_event {α : Type*} [Fintype α] {A B : Finset α} (sub : A⊆B) (ne : B.Nonempty) :
    (∑ a∈A,(uniform B ne).mass a)=(A.card:ℝ)/B.card := by
  calc
    _ = ∑ _a∈A, (B.card:ℝ)⁻¹ := sum_congr rfl (fun a ha => by rw [uniform_mass,if_pos (sub ha)])
    _ = _ := by simp [div_eq_mul_inv]

theorem edgeProb_event (C : Coloring V) (ne : 0<(triangles C).card) (v : V) :
    (∑ e∈redEdgesAt C v,(uniform (edges C 0) (card_pos.mp (red_nonempty C ne))).mass e) =
      edgeProb C v := uniform_event (red_at_sub C v) _

theorem crossProb_event (C : Coloring V) (v : V) (g : (neighbors C 1 v).Nonempty)
    (b : (neighbors C 2 v).Nonempty) :
    let P := uniform (neighbors C 1 v) g
    let Q := uniform (neighbors C 2 v) b
    (∑ u∈redCross C v,P.mass u.1*Q.mass u.2) = crossProb C v := by
  intro P Q
  calc
    _ = ∑ _u∈redCross C v, ((neighbors C 1 v).card:ℝ)⁻¹*((neighbors C 2 v).card:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hg,hb⟩ := mem_product.mp (mem_filter.mp hp).1
      simp only [P,Q,uniform_mass,if_pos hg,if_pos hb]
    _ = _ := by simp [crossProb,rooted_eq_cross,div_eq_mul_inv,mul_comm]

theorem equation3_1 (C : Coloring V) (ne : 0<(triangles C).card) :
    let P := rootLaw C ne
    log (triangles C).card=log (edges C 0).card+nats P+mean P (fun v => log (edgeProb C v)) := by
  intro P
  have rp : (0:ℝ)<(edges C 0).card := Nat.cast_pos.mpr (red_nonempty C ne)
  have one (v : V) : P.mass v*log (edgeProb C v)=P.mass v*log (rooted C v)-P.mass v*log (edges C 0).card := by
    rcases (P.nonneg v).eq_or_lt with z|pos
    · simp [←z]
    · rw [edgeProb,log_div (Nat.cast_pos.mpr (root_positive pos)).ne' rp.ne',mul_sub]
  simp only [mean,one,sum_sub_distrib,←sum_mul,P.total,one_mul]
  have eq := root_entropy C ne
  change nats P+_= _ at eq
  linarith

/-- Equations (3.2) and (3.3), according to the choice of incident edge
color. The endpoint and its unordered edge recover the chosen neighbor. -/
theorem incident_identity (C : Coloring V) (ne : 0<(triangles C).card) (c : Fin 3)
    (act : ∀ v, 0<(rootLaw C ne).mass v → 0<(neighbors C c v).card) :
    let P := rootLaw C ne
    log (triangles C).card=nats (edgeLaw C c P act)+rootGivenEdge C c P act -
      mean P (fun v => log (neighbors C c v).card) + mean P (fun v => log (rooted C v)) := by
  intro P
  have oriented := oriented_entropy C c P act
  have eq := root_entropy C ne
  change nats P+_= _ at eq
  dsimp only [rootGivenEdge,mean]
  linarith

theorem equation3_5 (C : Coloring V) (ne : 0<(triangles C).card) :
    let P := rootLaw C ne
    mean P (fun v => log (rooted C v))-mean P (fun v => log (neighbors C 1 v).card)-
      mean P (fun v => log (neighbors C 2 v).card)=mean P (fun v => log (crossProb C v)) := by
  intro P
  simp only [mean,←sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rcases (P.nonneg v).eq_or_lt with z|pos
  · simp [←z]
  · obtain ⟨gg,bb⟩ := root_neighbors pos
    have gp := (Nat.cast_pos.mpr gg : (0:ℝ)<_).ne'
    have bp := (Nat.cast_pos.mpr bb : (0:ℝ)<_).ne'
    rw [crossProb,log_div (Nat.cast_pos.mpr (root_positive pos)).ne' (mul_ne_zero gp bp),
      log_mul gp bp]
    ring

/-- The combined entropy identity (3.6), in natural-logarithm units. -/
theorem equation3_6 (C : Coloring V) (ne : 0<(triangles C).card) :
    let P := rootLaw C ne
    let g := fun (v : V) (hv : 0<P.mass v) => (root_neighbors hv).1
    let b := fun (v : V) (hv : 0<P.mass v) => (root_neighbors hv).2
    2*log (triangles C).card-log (edges C 0).card-nats (edgeLaw C 1 P g)-nats (edgeLaw C 2 P b) =
      mean P (fun v => log (edgeProb C v))+mean P (fun v => log (crossProb C v))+
      rootGivenEdge C 1 P g+rootGivenEdge C 2 P b := by
  intro P g b
  have a := equation3_1 C ne
  have d := equation3_5 C ne
  have h := root_entropy C ne
  change nats P + mean P (fun v => log (rooted C v))= _ at h
  linarith [incident_identity C ne 1 g,incident_identity C ne 2 b]

end
end KKEntropy.Rainbow
