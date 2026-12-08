import NearlyEven.Instance
import NearlyEven.PrefixGeometry

namespace NearlyEven
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ}

/-- A is the scanned end segment, C is one reserved block, and D is the union
of the other blocks. The family F consists of the allowed new leftovers. -/
structure ChildSpec (J : Instance V p n) (A C D : Finset V) (F : Finset (Finset V)) : Prop where
  ac : Disjoint A C
  ad : Disjoint A D
  dc : Disjoint D C
  partition : (D∪A)∪C=J.B
  ground : A.card≤C.card^2
  subsets : ∀R∈F,R⊆A
  family_bound : (F.card:ℝ)≤Real.exp ((C.card:ℝ)^(3/4:ℝ))

namespace ChildSpec
variable {J : Instance V p n} {A C D : Finset V} {F : Finset (Finset V)} (s : ChildSpec J A C D F)

def pull (T R : Finset V) : Finset ↥T := univ.filter (fun v=>v.val∈R)

omit [Fintype V] in
@[simp] theorem mem_pull {T R : Finset V} {v : ↥T} : v∈pull T R ↔ v.val∈R := by simp [pull]

omit [Fintype V] in
theorem map_pull {T R : Finset V} (sub : R⊆T) :
    (pull T R).map (Function.Embedding.subtype (·∈T))=R := by
  ext v
  exact ⟨fun h=>by obtain ⟨u,hu,rfl⟩ := mem_map.mp h; exact mem_pull.mp hu,
    fun h=>mem_map.mpr ⟨⟨v,sub h⟩,mem_pull.mpr h,rfl⟩⟩

omit [Fintype V] in
theorem card_pull {T R : Finset V} (sub : R⊆T) : (pull T R).card=R.card := by
  simpa only [card_map] using congrArg Finset.card (map_pull sub)

def edgeUp (T : Finset V) : Pair T↪Pair V where
  toFun e := ⟨e.val.map Subtype.val,by
    obtain ⟨e,ne⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b => simpa only [Sym2.map_mk,Sym2.mk_isDiag_iff] using
        (show a.val≠b.val from fun h=>ne (Sym2.mk_isDiag_iff.mpr (Subtype.ext h)))⟩
  inj' := fun _ _ h=>Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))

def up (T : Finset V) : Coord ↥T ↪ Coord V :=
  (edgeUp T).sumMap (Function.Embedding.subtype (·∈T))

def shift (J : Instance V p n) (D : Finset V) (ω : Coord V→Bit) (v : V) : Bit :=
  ∑x∈J.X∪D,edgeBit (J.graph ω) v x

include s in
theorem inB {v : V} (h : v∈A∪C) : v∈J.B := by rw [←s.partition]; simpa only [mem_union] using
  (show (v∈D ∨ v∈A) ∨ v∈C from (mem_union.mp h).elim (fun a=>Or.inl (Or.inr a)) Or.inr)

def child (ω : Coord V→Bit) : Instance ↥(A∪C) p C.card := by
  let T := A∪C
  let rate (v : ↥T) := if v.val∈C then flipRate (J.rate v.val) (shift J D ω v.val) else J.rate v.val
  have valid (v : ↥T) : min p (1-p)≤rate v ∧ rate v≤max p (1-p) := by
    have lo := J.low v
    have hi := J.high v
    by_cases hv : v.val∈C <;> simp only [rate,hv,if_false,if_true]
    · unfold flipRate
      split
      · exact ⟨lo,hi⟩
      · rcases le_total p (1-p) with h|h <;> simp [h] at * <;> constructor <;> linarith
    · exact ⟨lo,hi⟩
  exact {
    X := pull T A
    B := pull T C
    disjoint := disjoint_left.mpr (fun _ ha hc=>disjoint_left.mp s.ac (mem_pull.mp ha) (mem_pull.mp hc))
    cover := by ext v; simpa only [mem_union,mem_pull,mem_univ,iff_true] using mem_union.mp v.prop
    size_X := (card_pull (subset_union_left (s₂:=C))).le.trans s.ground
    size_B := card_pull subset_union_right
    F := F.image (pull T)
    subsets := by
      rintro _ h
      obtain ⟨R,hR,rfl⟩ := mem_image.mp h
      exact fun _ hv=>mem_pull.mpr (s.subsets R hR (mem_pull.mp hv))
    family_bound := (Nat.cast_le.mpr card_image_le).trans s.family_bound
    base := (J.graph ω).induce (T:Set V)
    rate := rate
    low := fun v=>(valid v).1
    high := fun v=>(valid v).2
    p_nonneg := J.p_nonneg
    p_le_one := J.p_le_one }

def childTape (J : Instance V p n) (A C D : Finset V) (ω : Coord V→Bit) : Coord ↥(A∪C)→Bit :=
  Sum.elim (fun e=>ω (.inl (edgeUp (A∪C) e))) (fun v=>ω (.inr v.val)+(if v.val∈C then shift J D ω v.val else 0))

end ChildSpec
end
end NearlyEven
