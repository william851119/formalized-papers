import EdgeInducibility.LocalPathCopies
import EdgeInducibility.LocalRelabel

namespace EdgeInducibility.LocalGraph.PathHost
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- The alternating string of 2k early vertices, followed by its two late vertices. -/
abbrev Core (k : ℕ) := (Fin k × Bool) ⊕ Bool
abbrev Host (k : ℕ) := (Fin k × Bool) ⊕ (Bool × Fin k)

def color : Core k→Bool := Sum.elim Prod.snd id
def number : Core k→ℕ := Sum.elim (fun x=>2*x.1.val+x.2.toNat) (fun b=>2*k+b.toNat)

def flag (x y : Core k) : Bool := match x,y with
  | .inl a,.inl b=>decide (number (.inl a)<number (.inl b))
  | .inl _,.inr _=>true
  | .inr _,.inl _=>false
  | .inr _,.inr _=>true

def skeleton (k : ℕ) : LocalGraph (Core k) where
  mult x y := if color x.1≠color y.1 ∧ x.2=flag x.1 y.1 ∧ y.2=flag y.1 x.1 then 1 else 0
  symm x y := by simp only [ne_comm (a:=color x.1) (b:=color y.1),and_comm (a:=x.2=_) (b:=y.2=_)]
  loopless _ _ _ := by simp

private theorem number_injective : Function.Injective (number (k:=k)) := by
  rintro (⟨i,a⟩|a) (⟨j,b⟩|b) h
  · cases a <;> cases b <;> simp [number] at h ⊢ <;> first | exact Fin.ext (by omega) | omega
  · have := i.isLt
    cases a <;> cases b <;> simp [number] at h <;> omega
  · have := j.isLt
    cases a <;> cases b <;> simp [number] at h <;> omega
  · cases a <;> cases b <;> simp_all [number]

theorem skeleton_acyclic (k : ℕ) : (skeleton k).Acyclic := by
  apply TopologicalOrder.acyclic (G:=skeleton k) ⟨⟨number,number_injective⟩,fun _=>true,?_⟩
  intro x y i j lt edge
  change number x<number y at lt
  change 0<(if _ then 1 else 0 : ℕ) at edge
  split at edge <;> rename_i h
  · rw [show i=flag x y from h.2.1]
    rcases x with ⟨a,p⟩|p <;> rcases y with ⟨b,q⟩|q <;> simp_all [flag]
    have := b.isLt
    cases p <;> cases q <;> simp [number] at lt <;> omega
  · omega

def part : Host k→Core k := Sum.elim Sum.inl (Sum.inr ∘ Prod.fst)
def index : Host k→Fin k := Sum.elim Prod.fst Prod.snd
def enlarge (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool) :=
  substitute (skeleton k) (clone H index) part σ

theorem enlarge_acyclic {H : LocalGraph (Fin k)} (h : H.Acyclic) : ∃σ,(enlarge H σ).Acyclic :=
  lemma4_10 _ _ (skeleton_acyclic k) (acyclic_clone h _) part

abbrev early (i : Fin k) (b : Bool) : Host k := .inl (i,b)
abbrev late (b : Bool) (i : Fin k) : Host k := .inr (b,i)

variable (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool)

theorem cross_single {x y : Host k} (opposite : color (part x)≠color (part y)) :
    (enlarge H σ).Single x y (flag (part x) (part y)) (flag (part y) (part x)) := by
  have ne : part x≠part y := fun h=>opposite (congrArg color h)
  intro i j
  simp [enlarge,substitute,skeleton,ne,opposite]

theorem cross_null {x y : Host k} (sep : part x≠part y) (same : color (part x)=color (part y)) :
    (enlarge H σ).Null x y := by intro i j; simp [enlarge,substitute,skeleton,sep,same]

private theorem early_lt {i j : Fin k} (lt : i<j) (p q : Bool) :
    number (part (early i p)) < number (part (early j q)) := by
  cases p <;> cases q <;> simp [part,number] <;> omega

/-- Paths entirely in the early alternating string. -/
theorem all_early {i j l : Fin k} (ij : i<j) (jl : j<l) (b : Bool) :
    (enlarge H σ).Wedge (early j b) (early i (!b)) (early l (!b)) := by
  have p := cross_single H σ (x:=early j b) (y:=early i (!b)) (by change b≠(!b); cases b <;> decide)
  have q := cross_single H σ (x:=early j b) (y:=early l (!b)) (by change b≠(!b); cases b <;> decide)
  have h1 := early_lt ij (!b) b
  have h2 := early_lt jl b (!b)
  refine ⟨?_,?_,cross_null H σ ?_ rfl⟩
  · have hn : flag (part (early j b)) (part (early i (!b)))=false := decide_eq_false (not_lt_of_ge h1.le)
    rw [hn] at p
    exact ⟨_,p⟩
  · have hp : flag (part (early j b)) (part (early l (!b)))=true := decide_eq_true h2
    rw [hp] at q
    exact ⟨_,q⟩
  · intro eq
    exact (ij.trans jl).ne (congrArg Prod.fst (Sum.inl.inj eq))

/-- The middle is early and the positive neighbor belongs to a late class. -/
theorem early_late {i j : Fin k} (ij : i<j) (b : Bool) (z : Fin k) :
    (enlarge H σ).Wedge (early j b) (early i (!b)) (late (!b) z) := by
  have p := cross_single H σ (x:=early j b) (y:=early i (!b)) (by change b≠(!b); cases b <;> decide)
  have q := cross_single H σ (x:=early j b) (y:=late (!b) z) (by change b≠(!b); cases b <;> decide)
  have h1 := early_lt ij (!b) b
  refine ⟨?_,⟨_,q⟩,cross_null H σ (by simp [part]) rfl⟩
  have hn : flag (part (early j b)) (part (early i (!b)))=false := decide_eq_false (not_lt_of_ge h1.le)
  rw [hn] at p
  exact ⟨_,p⟩

/-- The middle is one of the late vertices. -/
theorem late_middle (i j l : Fin k) (b : Bool) :
    (enlarge H σ).Wedge (late b j) (early i (!b)) (late (!b) l) := by
  exact ⟨⟨_,cross_single H σ (by change b≠(!b); cases b <;> decide)⟩,⟨_,cross_single H σ (by change b≠(!b); cases b <;> decide)⟩,
    cross_null H σ (by simp [part]) rfl⟩

end
end EdgeInducibility.LocalGraph.PathHost
