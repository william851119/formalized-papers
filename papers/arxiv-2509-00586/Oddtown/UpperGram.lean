import Oddtown.UpperDual
import Oddtown.UpperPrimitive

namespace Oddtown
open Finset Matrix Module
open scoped Classical
noncomputable section

def reduce (q : ℕ) {κ : Type*} (v : κ→ℤ) (x : κ) : ZMod q := v x

private theorem pair_relation {R I J K : Type*} [CommRing R]
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
    (U : I→K→R) (V W : J→K→R)
    (uu : ∀ i j, i≠j → U i ⬝ᵥ U j=0) (vv : ∀ i j, V i ⬝ᵥ V j=0)
    (vu : ∀ i j, V i ⬝ᵥ U j=0) (vw : ∀ i j, V i ⬝ᵥ W j=if i=j then 1 else 0)
    (u : I→R) (v w : J→R)
    (rel : (∑ i, u i • U i)+(∑ i, v i • V i)+(∑ i, w i • W i)=0) :
    (∀ i, w i=0) ∧ ∀ i, u i*(U i ⬝ᵥ U i)=0 := by
  have vanish (j : J) : w j=0 := by
    have eq := congrArg (dotProduct (V j)) rel
    simpa only [dotProduct_add,dotProduct_sum,dotProduct_smul,smul_eq_mul,vu,vv,vw,
      mul_zero,sum_const_zero,zero_add,mul_ite,mul_one,sum_ite_eq,mem_univ,ite_true,dotProduct_zero] using eq
  refine ⟨vanish,?_⟩
  intro i
  have uv (j : J) : U i ⬝ᵥ V j=0 := by rw [dotProduct_comm,vu]
  have eq := congrArg (dotProduct (U i)) rel
  simp only [dotProduct_add,dotProduct_sum,dotProduct_smul,smul_eq_mul,vanish,uv,mul_zero,
    zero_mul,sum_const_zero,add_zero,dotProduct_zero] at eq
  rwa [sum_eq_single i (fun j _ ne => by rw [uu i j ne.symm,mul_zero]) (by simp)] at eq

private theorem cast_relation {I K : Type*} [Fintype I] (q : ℕ) (c : I→ℤ) (A : I→K→ℤ)
    (rel : (∑ i, c i • A i)=0) : (∑ i, (c i : ZMod q) • reduce q (A i))=0 := by
  funext x
  have eq := congrArg (Int.cast (R:=ZMod q)) (congrFun rel x)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,Pi.zero_apply,
    Int.cast_zero,reduce] using eq

/-- The prime-power Gram bound for an independent selection of the
isotropic rows. Add one modular dual per selected row, then exclude a
primitive integer relation on the enlarged family. -/
theorem independent_gram_bound {p a : ℕ} [Fact p.Prime] (ha : 0<a)
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
    (u : I→K→ℤ) (v : J→K→ℤ)
    (nonzero : ∀ i, reduce (p^a) (u i) ⬝ᵥ reduce (p^a) (u i)≠0)
    (uu : ∀ i j, i≠j → reduce (p^a) (u i) ⬝ᵥ reduce (p^a) (u j)=0)
    (vv : ∀ i j, reduce (p^a) (v i) ⬝ᵥ reduce (p^a) (v j)=0)
    (vu : ∀ i j, reduce (p^a) (v i) ⬝ᵥ reduce (p^a) (u j)=0)
    (ind : LinearIndependent (ZMod p) (fun j => reduce p (v j))) :
    Fintype.card I+2*Fintype.card J ≤ Fintype.card K := by
  let q := p^a
  let M : Matrix J K (ZMod q) := Matrix.of (fun i => reduce q (v i))
  let φ := ZMod.castHom (dvd_pow_self p (by omega : a≠0)) (ZMod p)
  have same : (M.map φ).row = fun j => reduce p (v j) := by
    funext j x
    change φ (v j x : ZMod q) = _
    exact map_intCast ..
  obtain ⟨W,inverse⟩ := primePower_right_inverse ha M (same ▸ ind)
  choose w lw using fun (j : J) (x : K) => ZMod.intCast_surjective (W x j)
  have dual (i j : J) : reduce q (v i) ⬝ᵥ reduce q (w j)=if i=j then 1 else 0 := by
    have h := congrFun (congrFun inverse i) j
    simpa only [Matrix.mul_apply,Matrix.one_apply,Matrix.of_apply,M,dotProduct,reduce,lw] using h
  let A : I ⊕ (J ⊕ J) → K → ℤ := Sum.elim u (Sum.elim v w)
  have lin : LinearIndependent ℤ A := by
    apply independent_of_dvd_relations p (Fact.out : p.Prime).two_le A
    intro c rel
    let ca := fun i => c (.inl i)
    let cb := fun j => c (.inr (.inl j))
    let cc := fun j => c (.inr (.inr j))
    have modular (s : ℕ) :
        (∑ i, (ca i : ZMod s) • reduce s (u i))+(∑ j, (cb j : ZMod s) • reduce s (v j))+
          (∑ j, (cc j : ZMod s) • reduce s (w j))=0 := by
      simpa only [Fintype.sum_sum_type,A,Sum.elim_inl,Sum.elim_inr,ca,cb,cc,add_assoc] using
        cast_relation s c A rel
    obtain ⟨cz,az⟩ := pair_relation _ _ _ uu vv vu dual _ _ _ (modular q)
    have cc0 (j : J) : (cc j : ZMod p)=0 := by simpa using congrArg φ (cz j)
    have ca0 (i : I) : (ca i : ZMod p)=0 := by
      by_contra h
      have unit := unit_of_reduction ha (ca i : ZMod q) (by simpa using h)
      exact nonzero i ((unit.mul_right_inj).mp (by simpa using az i))
    have rest := modular p
    simp only [ca0,cc0,zero_smul,sum_const_zero,zero_add,add_zero] at rest
    have cb0 := Fintype.linearIndependent_iff.mp ind _ rest
    intro x
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rcases x with i|j
    · exact ca0 i
    · rcases j with j|j
      · exact cb0 j
      · exact cc0 j
  have := lin.fintype_card_le_finrank
  simp only [Fintype.card_sum,Module.finrank_pi] at this
  omega

end
end Oddtown
