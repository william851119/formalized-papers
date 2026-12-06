import Rainbow.Factors
import Rainbow.Weights
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Double counting incidences by the two ends of an unordered colored edge. -/

namespace Rainbow.Counting

variable {V : Type u} {g : Graph V} {c : Color}

/-- Choose an ordering of the two ends of each edge. A sum over both ends is
independent of this choice. -/
noncomputable def edgeEnds (e : Edges g c) : V × V :=
  (e.property.choose, e.property.choose_spec.choose)

theorem edgeEnds_spec (e : Edges g c) :
    e.val = endpoints (edgeEnds e).1 (edgeEnds e).2 ∧
      g.color (edgeEnds e).1 (edgeEnds e).2 = some c :=
  e.property.choose_spec.choose_spec

theorem edgeEnds_ne (e : Edges g c) : (edgeEnds e).1 ≠ (edgeEnds e).2 := by
  have hc := (edgeEnds_spec e).2
  intro h
  rw [h, g.loopless] at hc
  contradiction

private def fromDart (d : (x : V) × Neighbors g x c) : Edges g c :=
  ⟨endpoints d.1 d.2.val, d.1, d.2.val, rfl, d.2.property⟩

private noncomputable def toDart (s : Edges g c × Bool) : (x : V) × Neighbors g x c :=
  match s.2 with
  | false => ⟨(edgeEnds s.1).1, (edgeEnds s.1).2, (edgeEnds_spec s.1).2⟩
  | true => ⟨(edgeEnds s.1).2, (edgeEnds s.1).1, (g.symm _ _).trans (edgeEnds_spec s.1).2⟩

private theorem underlying (s : Edges g c × Bool) : fromDart (toDart s) = s.1 := by
  obtain ⟨e, bit⟩ := s
  apply Subtype.ext
  cases bit
  · exact (edgeEnds_spec e).1.symm
  · change endpoints (edgeEnds e).2 (edgeEnds e).1 = e.val
    rw [(edgeEnds_spec e).1]
    funext v
    exact propext or_comm

private theorem toDart_injective {s t : Edges g c × Bool} (h : toDart s = toDart t) : s = t := by
  have hfst : s.1 = t.1 := (underlying s).symm.trans ((congrArg fromDart h).trans (underlying t))
  rcases s with ⟨se, sb⟩
  rcases t with ⟨te, tb⟩
  change se = te at hfst
  subst te
  have hv := congrArg Sigma.fst h
  have hn := edgeEnds_ne se
  cases sb <;> cases tb <;> first | rfl | simp [toDart] at hv; grind

private theorem dart_ext {s t : (x : V) × Neighbors g x c}
    (h : s.1 = t.1) (k : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨a, ⟨b, ab⟩⟩
  rcases t with ⟨p, ⟨q, pq⟩⟩
  cases h
  cases k
  rfl

private theorem toDart_surjective (d : (x : V) × Neighbors g x c) :
    ∃ s, toDart s = d := by
  rcases d with ⟨x, ⟨y, hxy⟩⟩
  let e : Edges g c := fromDart ⟨x, ⟨y, hxy⟩⟩
  have he : endpoints x y = endpoints (edgeEnds e).1 (edgeEnds e).2 := (edgeEnds_spec e).1
  have u := congrFun he x
  have v := congrFun he y
  have hne : x ≠ y := by intro h; subst y; rw [g.loopless] at hxy; contradiction
  have cases' : (x = (edgeEnds e).1 ∧ y = (edgeEnds e).2) ∨
      (x = (edgeEnds e).2 ∧ y = (edgeEnds e).1) := by grind [endpoints]
  rcases cases' with h | h
  · exact ⟨(e, false), dart_ext h.1.symm h.2.symm⟩
  · exact ⟨(e, true), dart_ext h.1.symm h.2.symm⟩

open scoped Classical BigOperators

/-- Weighted handshake identity. The two summands on the right run in opposite
directions on the same unordered edge. Equal colors on different edges carry
their own separate summands. -/
theorem sum_neighbors_eq_sum_edges [Fintype V] {A : Type v} [AddCommMonoid A]
    (g : Graph V) (c : Color) (f : V → V → A) :
    (∑ x : V, ∑ y : Neighbors g x c, f x y.val) =
      ∑ e : Edges g c, (f (edgeEnds e).1 (edgeEnds e).2 + f (edgeEnds e).2 (edgeEnds e).1) := by
  classical
  let eqv : Edges g c × Bool ≃ ((x : V) × Neighbors g x c) :=
    Equiv.ofBijective toDart ⟨fun {_ _} h => toDart_injective h, toDart_surjective⟩
  let value (d : (x : V) × Neighbors g x c) := f d.1 d.2.val
  calc
    _ = ∑ d, value d := (Fintype.sum_sigma (f := value)).symm
    _ = ∑ s, value (eqv s) := (Equiv.sum_comp eqv value).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      simp [eqv, value, toDart, add_comm]

/-- For a color class, the sum of degrees counts every unordered edge twice. -/
theorem degree_sum [Fintype V] (g : Graph V) (c : Color) :
    (∑ x : V, Nat.card (Neighbors g x c)) = 2 * Nat.card (Edges g c) := by
  classical
  simpa [Nat.card_eq_fintype_card, mul_comm] using
    sum_neighbors_eq_sum_edges g c (fun _ _ => (1 : ℕ))

theorem sum_load_eq_sum_degrees [Fintype V] (g : Graph V) (c : Color)
    (t : V → Nat) (w : V → Int) :
    (∑ e : Edges g c, load t w (edgeEnds e)) =
      ∑ x : V, (Nat.card (Neighbors g x c) : Int) * (w x * (t x : Int)) := by
  classical
  simpa [load, Nat.card_eq_fintype_card, nsmul_eq_mul] using
    (sum_neighbors_eq_sum_edges g c (fun x _ => w x * (t x : Int))).symm

theorem sum_localTerms_eq_sum_neighbors [Fintype V] (g : Graph V) (c : Color)
    (t : V → Nat) (w : V → Int) :
    (∑ e : Edges g c, localTerms t w (edgeEnds e)) =
      ∑ x : V, w x ^ 2 * (t x : Int) * ∑ y : Neighbors g x c, ((t x : Int) + (t y.val : Int)) := by
  classical
  let F (x y : V) : Int := (w x ^ 2 * (t x : Int)) * ((t x : Int) + t y)
  calc
    _ = ∑ e : Edges g c, (F (edgeEnds e).1 (edgeEnds e).2 + F (edgeEnds e).2 (edgeEnds e).1) := by
      apply Finset.sum_congr rfl
      intro e _
      unfold localTerms F
      grind
    _ = ∑ x : V, ∑ y : Neighbors g x c, F x y.val := (sum_neighbors_eq_sum_edges g c F).symm
    _ = _ := by simp only [Finset.mul_sum, F]

end Rainbow.Counting
