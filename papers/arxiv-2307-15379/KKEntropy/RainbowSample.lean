import KKEntropy.RainbowGraph
import CliquePowers.EntropyBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

namespace KKEntropy.Rainbow
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def rootLaw (C : Coloring V) (nonempty : 0<(triangles C).card) : Law V where
  mass v := (rooted C v:ℝ)/(triangles C).card
  nonneg _ := by positivity
  total := by
    rw [←sum_div,←Nat.cast_sum,←triangle_count,div_self (Nat.cast_pos.mpr nonempty).ne']

theorem root_entropy (C : Coloring V) (nonempty : 0<(triangles C).card) :
    nats (rootLaw C nonempty) + ∑ v, (rootLaw C nonempty).mass v*log (rooted C v) =
      log (triangles C).card := by
  let P := rootLaw C nonempty
  have pos : (0:ℝ)<(triangles C).card := Nat.cast_pos.mpr nonempty
  change (∑ v, term (P.mass v)) + _=_
  rw [←sum_add_distrib]
  calc
    _ = ∑ v, P.mass v*log (triangles C).card := by
      apply sum_congr rfl
      intro v _
      change -((rooted C v:ℝ)/(triangles C).card*log ((rooted C v:ℝ)/(triangles C).card))+
        (rooted C v:ℝ)/(triangles C).card*log (rooted C v)=_
      by_cases z : rooted C v=0
      · simp [z,P,rootLaw]
      · rw [log_div (Nat.cast_ne_zero.mpr z) pos.ne']
        dsimp [P,rootLaw]
        ring
    _ = _ := by rw [←sum_mul,P.total,one_mul]

theorem root_positive {C : Coloring V} {ne : 0<(triangles C).card} {v : V} (h : 0<(rootLaw C ne).mass v) :
    0<rooted C v := by
  change 0<(rooted C v:ℝ)/(triangles C).card at h
  exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr ne)).mp h)

theorem root_neighbors {C : Coloring V} {ne : 0<(triangles C).card} {v : V}
    (h : 0<(rootLaw C ne).mass v) :
    0<(neighbors C 1 v).card ∧ 0<(neighbors C 2 v).card := by
  have pos := root_positive h
  rw [rooted_eq_cross] at pos
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hp).1
  exact ⟨card_pos.mpr ⟨p.1,a⟩,card_pos.mpr ⟨p.2,b⟩⟩

/-- Sample the root, then a uniformly chosen neighbor in the given color. -/
def orientedLaw (C : Coloring V) (c : Fin 3) (P : Law V)
    (active : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) : Law (V×V) where
  mass p := if p.2∈neighbors C c p.1 then P.mass p.1/(neighbors C c p.1).card else 0
  nonneg p := by split <;> positivity [(P.nonneg p.1)]
  total := by
    rw [Fintype.sum_prod_type,←P.total]
    apply sum_congr rfl
    intro v _
    rcases (P.nonneg v).eq_or_lt with z|pos
    · simp [←z]
    · simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
      field_simp [(Nat.cast_pos.mpr (active v pos) : (0:ℝ)<_).ne']

def edgeOf (p : V×V) : Finset V := {p.1,p.2}

def edgeLaw (C : Coloring V) (c : Fin 3) (P : Law V)
    (act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) :=
  push (orientedLaw C c P act) edgeOf

theorem oriented_expect (C : Coloring V) (c : Fin 3) (P : Law V)
    (act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) (f : V×V→ℝ) :
    ∑ p, (orientedLaw C c P act).mass p*f p =
      ∑ v, P.mass v*((∑ y∈neighbors C c v, f (v,y))/(neighbors C c v).card) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  simp only [orientedLaw,ite_mul,zero_mul,sum_ite_mem,univ_inter]
  rw [←mul_sum]
  ring

theorem oriented_first (C : Coloring V) (c : Fin 3) (P : Law V)
    (act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) (f : V→ℝ) :
    ∑ p, (orientedLaw C c P act).mass p*f p.1=∑ v, P.mass v*f v := by
  rw [oriented_expect]
  apply sum_congr rfl
  intro v _
  rcases (P.nonneg v).eq_or_lt with z|pos
  · simp [←z]
  · have := (Nat.cast_pos.mpr (act v pos) : (0:ℝ)<_).ne'
    simp [this,mul_div_cancel_left₀]

theorem oriented_entropy (C : Coloring V) (c : Fin 3) (P : Law V)
    (act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) :
    nats (orientedLaw C c P act)=nats P+∑ v, P.mass v*log (neighbors C c v).card := by
  let J := orientedLaw C c P act
  have one (p : V×V) : term (J.mass p)=J.mass p*(-log (P.mass p.1)+log (neighbors C c p.1).card) := by
    by_cases h : p.2∈neighbors C c p.1
    · have pos : (0:ℝ)<(neighbors C c p.1).card := Nat.cast_pos.mpr (card_pos.mpr ⟨p.2,h⟩)
      rcases (P.nonneg p.1).eq_or_lt with z|pv
      · simp only [J,orientedLaw,if_pos h,←z,zero_div,term,zero_mul,neg_zero]
      · simp only [J,orientedLaw,h,if_true,term,log_div pv.ne' pos.ne']
        ring
    · simp only [J,orientedLaw,if_neg h,term,zero_mul,neg_zero]
  change (∑ p, term (J.mass p))=_
  simp_rw [one]
  rw [oriented_first C c P act (fun v => -log (P.mass v)+log (neighbors C c v).card)]
  simp [nats,term,mul_add,sum_add_distrib]

/-- H(root | sampled edge) as a difference of joint and edge entropy.
The ordered endpoints encode the pair (root, unordered edge) injectively. -/
def rootGivenEdge (C : Coloring V) (c : Fin 3) (P : Law V)
    (act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) :=
  nats (orientedLaw C c P act)-nats (edgeLaw C c P act)

theorem rootGivenEdge_eq (C : Coloring V) (c : Fin 3) (P : Law V)
    (act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) :
    rootGivenEdge C c P act=given (orientedLaw C c P act) Prod.fst edgeOf := by
  unfold rootGivenEdge edgeLaw given
  apply congrArg (fun a : ℝ => a-nats (push (orientedLaw C c P act) edgeOf))
  symm
  apply nats_push_inj
  intro p q eq
  have first := congrArg Prod.snd eq
  have edge := congrArg Prod.fst eq
  change p.1=q.1 at first
  change ({p.1,p.2}:Finset V)={q.1,q.2} at edge
  apply Prod.ext first
  rw [first] at edge
  have l : p.2∈({q.1,q.2}:Finset V) := edge ▸ mem_insert_of_mem (mem_singleton_self _)
  have r : q.2∈({q.1,p.2}:Finset V) := edge ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at l r
  grind

end
end KKEntropy.Rainbow
