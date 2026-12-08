import BrownErdosSos.SharedVertices
import BrownErdosSos.AlteredCounts

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {N q t : ℕ}

theorem mem_markSet {B : Graph V} (z : Mark B N) (x : V×Fin N) :
    x∈markSet z ↔ ∃ h : x.1∈z.1.val,z.2 ⟨x.1,h⟩=x.2 := by
  constructor
  · intro hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact ⟨v.prop,rfl⟩
  · rintro ⟨h,eq⟩
    exact mem_image.mpr ⟨⟨x.1,h⟩,mem_attach ..,Prod.ext rfl eq⟩

theorem markSet_injective (B : Graph V) :
    Function.Injective (markSet (B:=B) (N:=N)) := by
  rintro ⟨p,z⟩ ⟨p',z'⟩ same
  have recover (p : B) (z : ↥p.val→Fin N) (v : V) :
      v∈p.val ↔ ∃u : Fin N,(v,u)∈markSet (⟨p,z⟩ : Mark B N) := by
    constructor
    · intro h; exact ⟨z ⟨v,h⟩,(mem_markSet _ _).mpr ⟨h,rfl⟩⟩
    · rintro ⟨u,mem⟩; exact ((mem_markSet _ _).mp mem).choose
  have eq : p=p' := Subtype.ext (Finset.ext (fun v=>by rw [recover p z,recover p' z',same]))
  subst p'
  congr 1
  funext v
  have mem := (mem_markSet (⟨p,z⟩ : Mark B N) (v.val,z v)).mpr ⟨v.prop,rfl⟩
  obtain ⟨_,h⟩ := (mem_markSet _ _).mp (same ▸ mem)
  exact h.symm

variable [Fintype V]

theorem mark_inside {B : Graph V} {F : Fin q→Transversal V N} {z : Mark B N} {i : Fin q}
    (h : i∈junctionScope F z) : markSet z⊆copyPoints (F i) := by
  obtain ⟨p,z⟩ := z
  have eq := (mem_filter.mp h).2
  change restriction p.val (F i)=z at eq
  subst z
  rw [mark_restriction]
  exact map_subset_map.mpr (subset_univ _)

/-- Add a cycle's copies in order. Every intermediate copy meets the preceding
union in t vertices, and the final copy has two distinct such t-sets. -/
private theorem cyclic_union_count {X : Type*} [DecidableEq X] {q t s : ℕ} (two : 2≤q)
    (A P : ℕ→Finset X) (size : ∀i,(A i).card=s) (ts : ∀i,(P i).card=t)
    (left : ∀i,P i⊆A i) (right : ∀i,P i⊆A (i+1)) (wrap : A q=A 0)
    (diff : P (q-2)≠P (q-1)) : ((range q).biUnion A).card+(q-1)*t+1≤q*s := by
  let U (j : ℕ) := (range j).biUnion A
  have inside {i j : ℕ} (lt : i<j) : A i⊆U j := subset_biUnion_of_mem A (mem_range.mpr lt)
  have step (i : ℕ) : U (i+1)=A i∪U i := by simp [U,range_add_one]
  have growth (i : ℕ) : (U (i+1)).card+i*t≤(i+1)*s := by
    induction i with
    | zero => simp [U,size]
    | succ i ih =>
      have meet : t≤(A (i+1)∩U (i+1)).card := by
        rw [←ts i]
        exact card_le_card (subset_inter (right i) ((left i).trans (inside (Nat.lt_succ_self i))))
      have cnt := card_union_add_card_inter (A (i+1)) (U (i+1))
      rw [←step,size] at cnt
      simp only [Nat.succ_mul] at ih ⊢
      omega
  have endL : P (q-2)⊆A (q-1)∩U (q-1) := subset_inter
    (by simpa only [show q-2+1=q-1 by omega] using right (q-2))
    ((left _).trans (inside (by omega)))
  have endR : P (q-1)⊆A (q-1)∩U (q-1) := subset_inter (left _) (by
    have := right (q-1)
    rw [show q-1+1=q by omega,wrap] at this
    exact this.trans (inside (by omega)))
  have extra : t<(A (q-1)∩U (q-1)).card := by
    by_contra! small
    exact diff ((eq_of_subset_of_card_le endL (small.trans_eq (ts _).symm)).trans
      (eq_of_subset_of_card_le endR (small.trans_eq (ts _).symm)).symm)
  have gr := growth (q-2)
  rw [show q-2+1=q-1 by omega] at gr
  have cnt := card_union_add_card_inter (A (q-1)) (U (q-1))
  rw [←step,show q-1+1=q by omega,size] at cnt
  change (U q).card+_+1≤_
  have ms : q*s=(q-1)*s+s := by conv_lhs => rw [show q=(q-1)+1 by omega,Nat.succ_mul]
  have mt : (q-1)*t=(q-2)*t+t := by conv_lhs => rw [show q-1=(q-2)+1 by omega,Nat.succ_mul]
  omega

theorem cycle_overlap {B : Graph V} (un : Uniform B t) (F : Fin q→Transversal V N)
    {c : CycleCode B q} (two : 2≤q) (fit : CycleFits F c) : t*q-t+1≤vertexOverlap F := by
  letI : NeZero q := ⟨by omega⟩
  let A (i : ℕ) := copyPoints (F (c.1 (Fin.ofNat q i)))
  let P (i : ℕ) := markSet (cycleMark F c (Fin.ofNat q i))
  have ts (i : ℕ) : (P i).card=t := by
    change (markSet (⟨_,_⟩ : Mark B N)).card=_
    rw [mark_restriction,card_map]
    exact un _ (c.2 (Fin.ofNat q i)).prop
  have left (i : ℕ) : P i⊆A i := mark_inside (F:=F) (z:=cycleMark F c (Fin.ofNat q i))
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have right (i : ℕ) : P i⊆A (i+1) := by
    have h := mark_inside (F:=F) (fit.2.2 (Fin.ofNat q i))
    have next : nextIndex (Fin.ofNat q i)=Fin.ofNat q (i+1) :=
      Fin.ext (Nat.mod_add_mod ..)
    simpa only [A,P,next] using h
  have diff : P (q-2)≠P (q-1) := by
    intro eq
    have bad := congrArg Fin.val (fit.2.1 (markSet_injective B eq))
    change (q-2)%q=(q-1)%q at bad
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at bad
    omega
  have count := cyclic_union_count (s:=Fintype.card V) two A P (fun i=>by simp [A,copyPoints]) ts left right
    (by simp [A]) diff
  have union : (range q).biUnion A=imageVertices F := by
    ext v
    simp only [imageVertices,mem_biUnion,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨i,_,h⟩; exact ⟨c.1 (Fin.ofNat q i),h⟩
    · rintro ⟨j,h⟩
      obtain ⟨i,rfl⟩ := (Finite.surjective_of_injective fit.1) j
      exact ⟨i.val,i.isLt,by simpa [A,copyPoints] using h⟩
  rw [union] at count
  unfold vertexOverlap
  have eq : t*q=(q-1)*t+t := by
    rw [Nat.mul_comm]; conv_lhs => rw [show q=(q-1)+1 by omega,Nat.succ_mul]
  omega

end
end BrownErdosSos.Alteration
