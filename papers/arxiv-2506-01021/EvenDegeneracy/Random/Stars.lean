import EvenDegeneracy.Random.GraphLaw

namespace EvenDegeneracy.Random
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def pair (v w : V) (ne : v≠w) : Pair V := ⟨s(v,w),fun h=>ne (Sym2.mk_isDiag_iff.mp h)⟩

def star (v : V) (B : Finset V) : Finset (Pair V) :=
  (B.erase v).attach.image (fun w=>pair v w.val (mem_erase.mp w.property).1.symm)

theorem mem_star (v : V) (B : Finset V) (e : Pair V) : e∈star v B ↔ ∃w∈B,e.val=s(v,w) := by
  constructor
  · intro he
    obtain ⟨w,_,eq⟩ := mem_image.mp he
    exact ⟨w.val,(mem_erase.mp w.property).2,(congrArg Subtype.val eq).symm⟩
  · rintro ⟨w,hw,eq⟩
    have ne : w≠v := by rintro rfl; exact e.property (eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
    exact mem_image.mpr ⟨⟨w,mem_erase.mpr ⟨ne,hw⟩⟩,mem_attach ..,Subtype.ext eq.symm⟩

def between (A B : Finset V) : Finset (Pair V) := A.biUnion (fun v=>star v B)
def potentialWithin (A : Finset V) := between A A

theorem mem_between (A B : Finset V) (e : Pair V) :
    e∈between A B ↔ ∃v∈A,∃w∈B,e.val=s(v,w) := by simp [between,mem_star]

theorem between_comm (A B : Finset V) : between A B=between B A := by
  ext e
  rw [mem_between,mem_between]
  constructor <;> rintro ⟨v,hv,w,hw,eq⟩ <;> exact ⟨w,hw,v,hv,eq.trans Sym2.eq_swap⟩

private theorem star_inj (v : V) (B : Finset V) :
    Function.Injective (fun w : ↥(B.erase v)=>pair v w.val (mem_erase.mp w.property).1.symm) := by
  intro w z eq
  apply Subtype.ext
  have h := Sym2.eq_iff.mp (congrArg Subtype.val eq)
  exact h.elim And.right (fun t=>t.2.trans t.1)

theorem star_card (v : V) (B : Finset V) : (star v B).card=(B.erase v).card := by
  simp [star,card_image_of_injective _ (star_inj v B)]

def edgeParity (G : SimpleGraph V) (S : Finset (Pair V)) : Bit := ∑e∈S,encode G e

theorem edgeParity_star (G : SimpleGraph V) (v : V) (B : Finset V) :
    edgeParity G (star v B) = (neighborCount G B v : Bit) := by
  rw [edgeParity,star,sum_image (fun _ _ _ _ h=>star_inj v B h)]
  have eq : B.filter (G.Adj v)=(B.erase v).filter (G.Adj v) := by
    ext w
    by_cases h : w=v <;> simp [h]
  simp only [encode,pair,mem_edgeSet,neighborCount,eq,←sum_boole]
  exact sum_attach (B.erase v) (fun w=>if G.Adj v w then (1:Bit) else 0)

end
end EvenDegeneracy.Random
