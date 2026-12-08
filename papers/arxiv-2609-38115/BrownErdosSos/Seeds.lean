import BrownErdosSos.Basic
import Mathlib.Data.Nat.Cast.WithTop
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Definitions 3.1 and 3.2. The vertex type is exactly the support of the
nonempty edge family. J records the t-sets reserved by an embedded copy. -/
structure Seed (V : Type*) [Fintype V] (r t : ℕ) where
  E : Graph V
  J : Graph V
  nonemptyE : E.Nonempty
  spanning : vertices E=univ
  uniformE : Uniform E r
  uniformJ : Uniform J t
  reserved : shadow E t⊆J

def Tight (B : Graph V) (d t : ℕ) := B.Nonempty ∧ (vertices B).card≤d*B.card+t

def tightCovers (E : Graph V) (d t : ℕ) (p : Finset V) :=
  E.powerset.filter fun B=>Tight B d t ∧ p⊆vertices B

/-- Minimum number of edges in a tight subgraph covering p, with infinity
when no tight subgraph has a vertex set containing p. -/
def mu (E : Graph V) (d t : ℕ) (p : Finset V) : WithTop ℕ :=
  (tightCovers E d t p).inf fun B=>(B.card : WithTop ℕ)

omit [Fintype V] in
theorem lt_mu_iff (E : Graph V) (d t b : ℕ) (p : Finset V) :
    (b : WithTop ℕ)<mu E d t p ↔
    ∀ B⊆E,Tight B d t → p⊆vertices B → b<B.card := by
  simp [mu,tightCovers,Finset.lt_inf_iff]

variable {r t : ℕ}

def Seed.ratio (S : Seed V r t) : ℝ := (S.E.card : ℝ)/S.J.card

/-- Girth above b means precisely that the minimum tight size for
every unreserved t-set exceeds b, including when the minimum is infinity. -/
def GirthAbove (S : Seed V r t) (b : ℕ) :=
  ∀ p : Finset V,p.card=t→p∉S.J→(b : WithTop ℕ)<mu S.E (r-t) t p

structure Friendly (S : Seed V r t) (a b : ℕ) : Prop where
  sparse : ∀ l,2≤l → l≤a → Free S.E ((r-t)*l+t-1) l
  oddFree : ∀ l,3≤l → l≤a → Odd l → Free S.E ((r-t)*l+t) l
  girth : GirthAbove S b

theorem Friendly.mono {S : Seed V r t} {a b a' b' : ℕ} (h : Friendly S a b)
    (ha : a'≤a) (hb : b'≤b) : Friendly S a' b' where
  sparse l low high := h.sparse l low (high.trans ha)
  oddFree l low high := h.oddFree l low (high.trans ha)
  girth p size outside := lt_of_le_of_lt (by exact_mod_cast hb) (h.girth p size outside)

theorem Friendly.strictFree {S : Seed V r t} {k : ℕ} (h : Friendly S k k)
    (low : 3≤k) (odd : Odd k) : StrictFree S.E (r-t) t k :=
  ⟨h.oddFree k low le_rfl odd,fun l lo hi=>h.sparse l lo hi.le⟩

end
end BrownErdosSos
