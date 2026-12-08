import HypergraphJoints.AxisGeometry

namespace HypergraphJoints.Axis.Axes
open Finset Function
open scoped Classical
noncomputable section
variable {d r : ℕ} (S : Axes d r) {V : Fin d → Type*} [∀ i, Fintype (V i)]

abbrev Fiber (i : Fin r) := (j : S.coords i) → V j
abbrev Copies (f : (i : Fin r) → S.Fiber (V := V) i → ℕ) (i : Fin r) :=
  (a : S.Fiber i) × Fin (f i a)
def restrict (x : (j : Fin d) → V j) (i : Fin r) : S.Fiber (V := V) i := fun j => x j

abbrev Supported (f : (i : Fin r) → S.Fiber (V := V) i → ℕ) :=
  {x : (j : Fin d) → V j // ∀ i, 0 < f i (S.restrict x i)}

def encode (j : Fin d) (x : V j) : ℝ := (Fintype.equivFin (V j) x).val

theorem encode_injective (j : Fin d) : Injective (encode (V := V) j) := by
  intro x y eq
  apply (Fintype.equivFin (V j)).injective
  apply Fin.ext
  unfold encode at eq
  exact_mod_cast eq

variable (f : (i : Fin r) → S.Fiber (V := V) i → ℕ)

def point (x : S.Supported f) : Space ℝ d := fun j => encode j (x.val j)
def copyFlat (i : Fin r) (v : S.Copies f i) : AffineSubspace ℝ (Space ℝ d) :=
  flat (S.coords i) (fun j => encode j.val (v.1 j))

def tuple (x : S.Supported f) (labels : (i : Fin r) → Fin (f i (S.restrict x.val i))) :
    S.pattern.Tuple (S.Copies f) :=
  fun e => ⟨S.restrict x.val e.1, labels e.1⟩

theorem tuple_forms (x : S.Supported f) (labels : (i : Fin r) → Fin (f i (S.restrict x.val i))) :
    S.pattern.Forms (S.Copies f) (S.copyFlat f) (S.point f x) (S.tuple f x labels) := by
  let p := S.point f x
  use AffineEquiv.constVAdd ℝ (Space ℝ d) p
  constructor
  · change p + 0 = p; exact add_zero _
  · intro e
    change flat (S.coords e.1) (fun j => p j) = _
    rw [S.edge_eq]
    exact translated _ p

/-- Each value supplies the stated number of distinct copies of its geometric
fiber. The marked points are the support of the integrand in Section 6.1. -/
def grid : Pattern.Configuration ℝ S.pattern (S.Supported f) (S.Copies f) where
  point := S.point f
  point_injective := by
    intro x y eq
    exact Subtype.ext (funext fun i => encode_injective i (congrFun eq i))
  flat := S.copyFlat f
  flat_nonempty i v := ⟨_, AffineSubspace.self_mem_mk' _ _⟩
  flat_dimension i v := finite_dim (S.coords i) _
  joint x := ⟨_, S.tuple_forms f x (fun i => ⟨0,x.property i⟩)⟩

theorem copies_card (i : Fin r) : Fintype.card (S.Copies f i) = ∑ x, f i x := by
  rw [Fintype.card_sigma]; simp

theorem mem_copyFlat (x : S.Supported f) (i : Fin r) (l : S.Copies f i) :
    S.point f x ∈ S.copyFlat f i l ↔ S.restrict x.val i = l.1 := by
  rw [copyFlat,mem_flat]
  exact ⟨fun h => funext fun j => encode_injective j.val (h j),
    fun eq j => congrArg (encode j.val) (congrFun eq j)⟩

theorem joint_support {x : (j : Fin d) → V j} :
    S.pattern.IsJoint (S.Copies f) (S.copyFlat f) (fun j => encode j (x j)) ↔
      ∀ i, 0 < f i (S.restrict x i) := by
  constructor
  · rintro ⟨T,hT⟩ i
    let e : S.pattern.Edge := ⟨i,default⟩
    have mem := hT.contains _ _ e
    have eq : S.restrict x i = (T e).1 := funext fun j =>
      encode_injective j.val ((mem_flat.mp mem) j)
    rw [eq]
    exact (T e).2.pos
  · exact fun hx => (S.grid f).joint ⟨x,hx⟩

end
end HypergraphJoints.Axis.Axes
