import ConvexHoles.CriticalCoreWitness
import ConvexHoles.ReflexWindowTypes

namespace ConvexHoles.ReflexWindow
open Finset
open scoped Classical
noncomputable section

private def four : Finset ℕ := {4,5,6,7}
private theorem in_four {j : ℕ} : core j=true ↔ j∈four := by
  simp [core,four]
  omega

private theorem no_triangle {S : Finset (Space 2)} (cv : ConvexPosition S)
    {p a b c : Space 2} (ps : p∈S) (as_ : a∈S) (bs : b∈S) (cs : c∈S) :
    ¬InTriangleCertificate tripleSign p a b c := by
  rintro ⟨ori,l,m,r⟩
  simp only [tripleSign,decide_eq_true_eq] at ori l m r
  have ne {u v x : Space 2} (h : 0<planarOrientation u v x) : u≠x := by rintro rfl; simp at h
  exact not_convex_of_triangle ps (mem_erase.mpr ⟨ne l,as_⟩) (mem_erase.mpr ⟨ne m,bs⟩)
    (mem_erase.mpr ⟨ne r,cs⟩) ori l.le m.le r.le cv

/-- Choose the convex-core alternative or identify the actual two outer
right vertices and the inner point in the four selected right vertices. -/
theorem mark_critical_core (P : NamedPlane 9) {A B : Finset (Space 2)}
    (gp : GeneralPosition (B∪A)) (crit : CriticalSplit B A) (dis : Disjoint B A)
    (na : ¬ConvexPosition A) (two : (outerIn B A).card=2) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (left : ∀i : Fin 9,i.val<4 → (P.label i).val∈A)
    (right : ∀i : Fin 9,4 ≤ i.val → (P.label i).val∈B) :
    ∃mark : ℕ→ℕ→ℕ→Prop,MarkedCases {P with marked:=mark} := by
  let S := four.image P.point
  have bound {j} (cj : core j=true) : 4≤j ∧ j<8 := by simpa [core] using cj
  have member {j} (cj : core j=true) : P.point j∈S := mem_image_of_mem _ (in_four.mp cj)
  have low {j : ℕ} (hj : j<4) : P.point j∈A := by
    let i : Fin 9 := ⟨j,by omega⟩
    exact (show P.point i.val∈A by rw [P.point_val]; exact left i hj)
  have high {j : ℕ} (lo : 4≤j) (hi : j<9) : P.point j∈B := by
    let i : Fin 9 := ⟨j,hi⟩
    exact (show P.point i.val∈B by rw [P.point_val]; exact right i lo)
  have inj {i j : ℕ} (bi : i<9) (bj : j<9) (eq : P.point i=P.point j) : i=j := by
    let a : Fin 9 := ⟨i,bi⟩
    let b : Fin 9 := ⟨j,bj⟩
    exact congrArg Fin.val (P.label.injective (Subtype.ext (by simpa only [←P.point_val] using (show P.point a.val=P.point b.val from eq))))
  have sb : S⊆B := by
    rintro _ mem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    obtain ⟨lo,hi⟩ := bound (in_four.mpr hj)
    exact high lo (by omega)
  have card : S.card=4 := by
    rw [show S=four.image P.point from rfl,Finset.card_image_iff.mpr ?_]
    · decide
    · intro i im j jm eq
      have := bound (in_four.mpr im)
      have := bound (in_four.mpr jm)
      exact inj (by omega) (by omega) eq
  let h := -(EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
  have div (b) (hb : b∈B) (a) (ha : a∈A) : h b<h a := neg_lt_neg (sep a ha b hb)
  rcases critical_core_witness gp crit dis na two sb card.ge h div with cv|⟨p,pm,u,um,v,vm,pu,pv,uv,ori,tri,empty⟩
  · let mark (p u v : ℕ) := (p,u,v)=(0,0,0)
    refine ⟨mark,⟨(0,0,0),List.mem_cons_self,rfl⟩,?_,?_⟩
    · intro _ p a b c pc ac bc cc
      exact no_triangle cv (member pc) (member ac) (member bc) (member cc)
    · intro p u v ismark ne
      exact (ne ismark).elim
  · obtain ⟨i,fi,rfl⟩ := mem_image.mp pm
    obtain ⟨j,fj,rfl⟩ := mem_image.mp um
    obtain ⟨k,fk,rfl⟩ := mem_image.mp vm
    let mark (p u v : ℕ) := (p,u,v)=(i,j,k)
    have ij : i≠j := fun eq=>pu (congrArg P.point eq)
    have ik : i≠k := fun eq=>pv (congrArg P.point eq)
    have jk : j≠k := fun eq=>uv (congrArg P.point eq)
    have cs (x : ℕ) (fx : x∈four) : x∈([4,5,6,7] : List ℕ) := by simpa [four] using fx
    have chosen : (i,j,k)∈candidates := by
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨i,cs _ fi,List.mem_flatMap.mpr ⟨j,cs _ fj,?_⟩⟩
      exact List.mem_filterMap.mpr ⟨k,cs _ fk,by simp [ij,ik,jk]⟩
    have bdi := bound (in_four.mpr fi)
    have bdj := bound (in_four.mpr fj)
    have bdk := bound (in_four.mpr fk)
    refine ⟨mark,⟨_,chosen,rfl⟩,?_,?_⟩
    · intro base
      have e : 0=i := congrArg Prod.fst (show (0,0,0)=(i,j,k) from base)
      omega
    · intro p u v mk _
      obtain ⟨rfl,rfl,rfl⟩ : p=i ∧ u=j ∧ v=k := by simpa [mark] using mk
      refine ⟨ori,?_,?_⟩
      · intro b lo hi bi bj bk
        exact tri _ (high lo hi) (fun eq=>bi (inj hi (by omega) eq)) (fun eq=>bj (inj hi (by omega) eq))
          (fun eq=>bk (inj hi (by omega) eq))
      · intro a ha
        exact empty _ (low ha)

end
end ConvexHoles.ReflexWindow
