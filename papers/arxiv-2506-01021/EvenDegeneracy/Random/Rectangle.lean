import EvenDegeneracy.Random.BlockUniform
import EvenDegeneracy.Random.UnbalancedTheorem

namespace EvenDegeneracy.Random.Bipartite
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {A B C D J : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype J]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq J]

/-- Degree parities on a rectangular array indexed by arbitrary finite alphabets. -/
def degrees (x : A×B→Bit) : A⊕B→Bit := Sum.elim (fun a=>∑b,x (a,b)) (fun b=>∑a,x (a,b))

def rectangleLaw (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : ℝ) (hp : 0≤p) (hq : p≤1) := push (iidBits p hp hq (A×B)) degrees

theorem rectangle_relabel (e : A≃C) (f : B≃D) {p ε : ℝ} (hp : 0≤p) (hq : p≤1) (sm : ε<1)
    (old : FixParityUniform ε (rectangleLaw A B p hp hq) 0) :
    FixParityUniform ε (rectangleLaw C D p hp hq) 0 := by
  let g := e.prodCongr f
  have recode := iid_relabel g hp hq
  have transp := fixed_relabel (e.sumCongr f) sm _ 0 old
  unfold rectangleLaw at transp ⊢
  rw [←recode,push_comp]
  rw [push_comp] at transp
  have eq : (degrees (A:=C) (B:=D)) ∘ (fun (x : A×B→Bit) v=>x (g.symm v)) =
      (fun (u : A⊕B→Bit) c=>u ((e.sumCongr f).symm c)) ∘ degrees := by
    funext x c
    cases c with
    | inl a => exact Equiv.sum_comp f.symm (fun b=>x (e.symm a,b))
    | inr b => exact Equiv.sum_comp e.symm (fun a=>x (a,f.symm b))
  rwa [eq]

theorem rectangle_swap {p ε : ℝ} (hp : 0≤p) (hq : p≤1) (sm : ε<1)
    (old : FixParityUniform ε (rectangleLaw A B p hp hq) 0) :
    FixParityUniform ε (rectangleLaw B A p hp hq) 0 := by
  have recode := iid_relabel (Equiv.prodComm A B) hp hq
  have transp := fixed_relabel (Equiv.sumComm A B) sm _ 0 old
  unfold rectangleLaw at transp ⊢
  rw [←recode,push_comp]
  rw [push_comp] at transp
  convert transp using 2
  funext x c
  cases c <;> rfl

section Blocks
variable {F : J→Type*} [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]

def splitArray : (A × (Σj,F j) → Bit) ≃ (∀j,A × F j→Bit) where
  toFun x j ab := x (ab.1,⟨j,ab.2⟩)
  invFun y ab := y ab.2.1 (ab.1,ab.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_law {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    push (iidBits p hp hq (A × (Σj,F j))) splitArray =
      independentBlocks (fun j=>iidBits p hp hq (A×F j)) := by
  apply Law.ext_mass
  intro y
  rw [push_mass]
  simp only [Equiv.apply_eq_iff_eq_symm_apply,sum_ite_eq',mem_univ,if_true,iidBits,independentBlocks,
    Fintype.prod_prod_type,Fintype.prod_sigma]
  exact prod_comm (s:=(univ : Finset A)) (t:=(univ : Finset J)) (f:=fun a j=>∏b,bitMass p (y j (a,b)))

theorem rectangle_decomposed {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    rectangleLaw A (Σj,F j) p hp hq =
      push (independentBlocks (fun j=>rectangleLaw A (F j) p hp hq)) BlockParity.collapse := by
  unfold rectangleLaw
  rw [←push_blocks,←split_law,push_comp,push_comp]
  congr 1
  funext x c
  cases c with
  | inl a => exact Fintype.sum_sigma (fun b=>x (a,b))
  | inr b => rfl

theorem rectangle_blocks [Nonempty A] [Nonempty J] {p ε δ : ℝ} (hp : 0≤p) (hq : p≤1) (sm : ε<1) (ds : δ<1)
    (budget : (Fintype.card J:ℝ)*ε≤δ) (each : ∀j,FixParityUniform ε (rectangleLaw A (F j) p hp hq) 0) :
    FixParityUniform δ (rectangleLaw A (Σj,F j) p hp hq) 0 := by
  rw [rectangle_decomposed]
  exact BlockParity.collapse_close _ sm ds budget each

end Blocks
end
end EvenDegeneracy.Random.Bipartite
