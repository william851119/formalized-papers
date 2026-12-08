import VertexMinor.PivotTransform
import EvenDegeneracy.Random.GraphLaw
import Mathlib.Data.Nat.Choose.Sum

namespace VertexMinor.Blocks
open SimpleGraph Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {U W V : Type*}

def left (e : U⊕W ≃ V) : U ↪ V := Function.Embedding.inl.trans e.toEmbedding
def right (e : U⊕W ≃ V) : W ↪ V := Function.Embedding.inr.trans e.toEmbedding

private def join (A : SimpleGraph U) (B : SimpleGraph W) (X : U×W→Bit) : SimpleGraph (U⊕W) where
  Adj a b := match a,b with
    | .inl i,.inl j => A.Adj i j
    | .inr i,.inr j => B.Adj i j
    | .inl i,.inr j => X (i,j)=1
    | .inr j,.inl i => X (i,j)=1
  symm := ⟨by rintro (i|i) (j|j) h <;> first | exact A.adj_symm h | exact B.adj_symm h | exact h⟩
  loopless := ⟨by rintro (i|i) <;> first | exact A.loopless.irrefl i | exact B.loopless.irrefl i⟩

def assemble (e : U⊕W ≃ V) (A : SimpleGraph U) (B : SimpleGraph W) (X : U×W→Bit) : SimpleGraph V :=
  (join A B X).comap e.symm

@[simp] theorem assemble_left (e : U⊕W ≃ V) (A : SimpleGraph U) (B : SimpleGraph W) (X : U×W→Bit) :
    (assemble e A B X).comap (left e)=A := by ext i j; simp [assemble,left,comap_adj,join]

@[simp] theorem assemble_right (e : U⊕W ≃ V) (A : SimpleGraph U) (B : SimpleGraph W) (X : U×W→Bit) :
    (assemble e A B X).comap (right e)=B := by ext i j; simp [assemble,right,comap_adj,join]

@[simp] theorem assemble_cross (e : U⊕W ≃ V) (A : SimpleGraph U) (B : SimpleGraph W) (X : U×W→Bit)
    (i : U) (j : W) : Kernel.of_adj (assemble e A B X) (left e i) (right e j)=X (i,j) := by
  rcases bit_cases (X (i,j)) with h|h <;> simp [Kernel.of_adj,assemble,left,right,comap_adj,join,h]

def decomposition (e : U⊕W ≃ V) : SimpleGraph V ≃ SimpleGraph U × SimpleGraph W × (U×W→Bit) where
  toFun G := (G.comap (left e),G.comap (right e),fun z=>Kernel.of_adj G (left e z.1) (right e z.2))
  invFun z := assemble e z.1 z.2.1 z.2.2
  left_inv G := by
    ext a b
    obtain ⟨(i|i),rfl⟩ := e.surjective a
    all_goals obtain ⟨(j|j),rfl⟩ := e.surjective b
    all_goals simp [assemble,comap_adj,join,Kernel.of_adj,left,right,G.adj_comm]
  right_inv := by rintro ⟨A,B,X⟩; simp

def mapPair (e : U ↪ V) (j : Pair U) : Pair V :=
  ⟨j.val.map e,fun h=>j.prop ((Sym2.isDiag_map e.injective).mp h)⟩

private def place (e : U⊕W ≃ V) : (Pair U ⊕ Pair W) ⊕ (U×W) → Pair V
  | .inl (.inl i) => mapPair (left e) i
  | .inl (.inr j) => mapPair (right e) j
  | .inr (i,j) => ⟨s(left e i,right e j),by simp [left,right]⟩

private theorem choose2_add (a b : ℕ) :
    (a+b).choose 2=a.choose 2+b.choose 2+a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.choose_succ_succ,Nat.choose_succ_succ b 1,Nat.choose_one_right,Nat.choose_one_right,ih]
    ring

/-- Split every unordered edge into the left block, the right block, or one ordered cross pair. -/
def pairEquiv [Fintype V] [Fintype U] [Fintype W] (e : U⊕W ≃ V) :
    (Pair U ⊕ Pair W) ⊕ (U×W) ≃ Pair V := by
  apply Equiv.ofBijective (place e)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,?_⟩
  · rintro ⟨z,nd⟩
    induction z using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨(i|i),rfl⟩ := e.surjective a
      all_goals obtain ⟨(j|j),rfl⟩ := e.surjective b
      · exact ⟨.inl (.inl ⟨s(i,j),fun h=>nd (by simpa using (Sym2.mk_isDiag_iff.mp h))⟩),rfl⟩
      · exact ⟨.inr (i,j),rfl⟩
      · exact ⟨.inr (j,i),Subtype.ext (Sym2.eq_swap ..)⟩
      · exact ⟨.inl (.inr ⟨s(i,j),fun h=>nd (by simpa using (Sym2.mk_isDiag_iff.mp h))⟩),rfl⟩
  · have card := Fintype.card_congr e
    simp only [Fintype.card_sum] at card
    simp only [Fintype.card_sum,Fintype.card_prod,Pair,Sym2.card_subtype_not_diag,←card,choose2_add]

variable [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

private theorem encode_mapPair {D C : Type*} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    (G : SimpleGraph C) (f : D ↪ C) (a : Pair D) : encode G (mapPair f a)=encode (G.comap f) a := by
  obtain ⟨a,na⟩ := a
  induction a using Sym2.inductionOn with
  | _ i j => rfl

/-- The mass of an assembled graph factors across the two induced graphs and all cross edges. -/
theorem graphLaw_assemble (e : U⊕W ≃ V) (p : ℝ) (hp : 0≤p) (hq : p≤1)
    (A : SimpleGraph U) (B : SimpleGraph W) (X : U×W→Bit) :
    (graphLaw V p hp hq).mass (assemble e A B X) =
      (graphLaw U p hp hq).mass A*(graphLaw W p hp hq).mass B*(iidBits p hp hq (U×W)).mass X := by
  let G := assemble e A B X
  simp only [graphLaw_mass]
  rw [←Equiv.prod_comp (pairEquiv e) (fun t=>bitMass p (encode G t))]
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  have leftBit (z : Pair U) : encode G (pairEquiv e (.inl (.inl z)))=encode A z := by
    change encode G (mapPair (left e) z)=_
    rw [encode_mapPair,assemble_left]
  have rightBit (z : Pair W) : encode G (pairEquiv e (.inl (.inr z)))=encode B z := by
    change encode G (mapPair (right e) z)=_
    rw [encode_mapPair,assemble_right]
  have crossBit (z : U×W) : encode G (pairEquiv e (.inr z))=X z := by
    change Kernel.of_adj (assemble e A B X) (left e z.1) (right e z.2)=X z
    exact assemble_cross ..
  simp only [leftBit,rightBit,crossBit]
  rfl

/-- Exact expectation over the two independent induced graphs and independent cross bits. -/
theorem sum_graphLaw (e : U⊕W ≃ V) (p : ℝ) (hp : 0≤p) (hq : p≤1) (f : SimpleGraph V→ℝ) :
    ∑ G,(graphLaw V p hp hq).mass G*f G =
      ∑ A,(graphLaw U p hp hq).mass A * ∑ B,(graphLaw W p hp hq).mass B *
        ∑ X,(iidBits p hp hq (U×W)).mass X * f (assemble e A B X) := by
  rw [←(decomposition e).symm.sum_comp (fun G=>(graphLaw V p hp hq).mass G*f G)]
  simp only [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro X _
  change (graphLaw V p hp hq).mass (assemble e A B X)*f (assemble e A B X) = _
  rw [graphLaw_assemble]
  ring

end
end VertexMinor.Blocks
