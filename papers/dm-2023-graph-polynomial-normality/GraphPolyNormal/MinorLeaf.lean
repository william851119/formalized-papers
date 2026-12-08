import GraphPolyNormal.Subdivision

namespace GraphPolyNormal.ForestDet
open Finset Matrix
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def minor (M : Matrix V V ℝ) (S : Finset V) :=
  (M.submatrix (fun x:↥S=>x.val) (fun x:↥S=>x.val)).det

def separate {S : Finset V} {v : V} (hv : v∈S) : Unit ⊕ ↥(S.erase v) ≃ ↥S where
  toFun := Sum.elim (fun _=>⟨v,hv⟩) (fun x=>⟨x.val,(mem_erase.mp x.prop).2⟩)
  invFun x := if h : x.val=v then .inl () else .inr ⟨x.val,mem_erase.mpr ⟨h,x.prop⟩⟩
  left_inv := by
    rintro (⟨⟩|x)
    · simp
    · simp [(mem_erase.mp x.prop).1]
  right_inv := by
    intro x; dsimp only; split
    next h=>exact Subtype.ext h.symm
    next=>rfl

theorem minor_row (M : Matrix V V ℝ) {S : Finset V} {v : V} (hv : v∈S)
    (off : ∀j∈S,j≠v→M v j=0) : minor M S = M v v*minor M (S.erase v) := by
  let e := separate hv
  let K := M.submatrix (fun x:↥S=>x.val) (fun x:↥S=>x.val)
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _=>M v v
  let C : Matrix ↥(S.erase v) Unit ℝ := Matrix.of fun x _=>M x.val v
  let D := M.submatrix (fun x:↥(S.erase v)=>x.val) (fun x:↥(S.erase v)=>x.val)
  have blocks : K.submatrix e e=Matrix.fromBlocks A 0 C D := by
    ext i j
    cases i with
    | inl _ =>
      cases j with
      | inl _=>rfl
      | inr j=>exact off j.val (mem_erase.mp j.prop).2 (mem_erase.mp j.prop).1
    | inr i=>cases j <;> rfl
  change K.det=M v v*D.det
  rw [←det_submatrix_equiv_self e K,blocks,det_fromBlocks_zero₁₂,det_unique]
  rfl

theorem minor_col (M : Matrix V V ℝ) {S : Finset V} {v : V} (hv : v∈S)
    (off : ∀j∈S,j≠v→M j v=0) : minor M S=M v v*minor M (S.erase v) := by
  have tr (T : Finset V) : minor Mᵀ T=minor M T := det_transpose _
  simpa only [tr,transpose_apply] using minor_row Mᵀ hv off

theorem minor_congr {M N : Matrix V V ℝ} {S : Finset V}
    (same : ∀i∈S,∀j∈S,M i j=N i j) : minor M S=minor N S := by
  unfold minor; congr 1; ext i j; exact same _ i.prop _ j.prop

theorem minor_update (M : Matrix V V ℝ) {S : Finset V} {v : V} (hv : v∈S) (f : V→ℝ) :
    minor (M.updateRow v f) S =
      ((M.submatrix (fun x:↥S=>x.val) (fun x:↥S=>x.val)).updateRow ⟨v,hv⟩ (fun x=>f x.val)).det := by
  unfold minor; congr 1; ext i j
  by_cases eq : i.val=v
  · have e : i=⟨v,hv⟩ := Subtype.ext eq
    simp [e]
  · have e : i≠⟨v,hv⟩ := fun h=>eq (congrArg Subtype.val h)
    simp [Matrix.submatrix_apply,updateRow_ne,e,eq]

theorem minor_swap_cols (M : Matrix V V ℝ) {S : Finset V} {v w : V}
    (hv : v∈S) (hw : w∈S) (ne : v≠w) :
    minor (M.submatrix id (Equiv.swap v w)) S= -minor M S := by
  let a : ↥S := ⟨v,hv⟩
  let b : ↥S := ⟨w,hw⟩
  have ab : a≠b := fun h=>ne (congrArg Subtype.val h)
  have same (j : ↥S) : Equiv.swap v w j.val=(Equiv.swap a b j).val := by
    by_cases ja : j=a
    · simp [ja,a,b]
    by_cases jb : j=b
    · simp [jb,a,b]
    have jv : j.val≠v := fun h=>ja (Subtype.ext h)
    have jw : j.val≠w := fun h=>jb (Subtype.ext h)
    simp [Equiv.swap_apply_of_ne_of_ne,jv,jw,ja,jb]
  let K := M.submatrix (fun x:↥S=>x.val) (fun x:↥S=>x.val)
  have eq : (M.submatrix id (Equiv.swap v w)).submatrix (fun x:↥S=>x.val) (fun x:↥S=>x.val) =
      K.submatrix id (Equiv.swap a b) := by ext i j; exact congrArg (M i.val) (same j)
  unfold minor
  rw [eq,det_permute',Equiv.Perm.sign_swap ab]
  simp [K]

end
end GraphPolyNormal.ForestDet
