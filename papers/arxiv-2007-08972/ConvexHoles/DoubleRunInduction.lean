import ConvexHoles.RunPropagationStep

namespace ConvexHoles.ForwardOrder
open Finset
open scoped Classical
noncomputable section

/-- The two assertions proved by induction inside Claim 12.4, together
with the strict side and the horizontal inequality in its statement. -/
structure RunInterior (p t m u z : Space 2) : Prop where
  quad : RunQuad p t m u
  side : 0<planarOrientation u p z
  left : z 0<p 0
  inside : z∈convexHull ℝ ({p,t,m,u}:Set (Space 2))

/-- The complete induction of Claim 12.4 on the actual ordered wedge
occupants. The first comparison is exactly Claim 12.3 and all later
comparisons are obtained within the proof. -/
theorem double_run_induction {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    {i j : ℕ} (span : i+1<j) (fit : j≤(forwardRays A c).card) (many : 6≤B.card)
    {p q : Space 2} (between : ℕ → Space 2) (first : wedgeOccupants A B c i={p,q}) (qleft : q 0<p 0)
    (single : ∀k,i<k → k<j → wedgeOccupants A B c k={between k})
    (last : (wedgeOccupants A B c j).card=2)
    (firstSide : 0<planarOrientation p q (between (i+1))) :
    ∀k (lo : i<k) (hi : k<j),RunInterior p (if k=i+1 then q else between (k-1))
      (F.ray ⟨k-1,by omega⟩) (F.ray ⟨k,by omega⟩) (between k) := by
  have distinct : p≠q := fun e=>qleft.ne (congrArg (fun x : Space 2=>x 0) e.symm)
  have firstSize : (wedgeOccupants A B c i).card=2 := by rw [first];simp [distinct]
  have three := three_rays_in_double_run (k:=i+1) (by omega) span fit many firstSize
    (by rw [single _ (by omega) span];simp) last
  have pm : p∈wedgeOccupants A B c i := by simp [first]
  have qm : q∈wedgeOccupants A B c i := by simp [first]
  obtain ⟨pb,pi⟩ := mem_filter.mp pm
  obtain ⟨qb,qi⟩ := mem_filter.mp qm
  have info (k) (lo : i<k) (hi : k<j) : between k∈B ∧ wedgeIndex A c (between k)=k := by
    have mem : between k∈wedgeOccupants A B c k := by rw [single _ lo hi];exact mem_singleton_self _
    exact mem_filter.mp mem
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro lo hi
    let m : Fin (forwardRays A c).card := ⟨k-1,by omega⟩
    let u : Fin (forwardRays A c).card := ⟨k,by omega⟩
    have next : u.val=m.val+1 := by change k=k-1+1;omega
    obtain ⟨zb,zi⟩ := info _ lo hi
    have curr (x) (xm : x∈wedgeOccupants A B c u.val) : x=between k := by
      change x∈wedgeOccupants A B c k at xm
      simpa [single _ lo hi] using xm
    have cap : wedgeIndex A c p≤m.val := by change _≤k-1;omega
    by_cases base : k=i+1
    · have mi : m.val=i := by change k-1=i;omega
      have two : (wedgeOccupants A B c m.val).card=2 := mi ▸ firstSize
      obtain ⟨x,y,eq,yx,s₁,s₂,s₃,s₄⟩ := F.initial_double_quad gp sep no xinj ca inner outer three (m:=m) (u:=u) next two
      have pair : ({x,y}:Finset _)={p,q} := eq.symm.trans (mi ▸ first)
      have ex : x=p ∧ y=q := by
        have xm : x∈({p,q}:Finset _) := pair ▸ mem_insert_self x {y}
        have ym : y∈({p,q}:Finset _) := pair ▸ (show y∈({x,y}:Finset _) by simp)
        simp only [mem_insert,mem_singleton] at xm ym
        rcases xm with xp|xq <;> rcases ym with yp|yq
        · rw [xp,yp] at yx
          exact False.elim (yx.false)
        · exact ⟨xp,yq⟩
        · rw [xq,yp] at yx
          exact False.elim (qleft.not_gt yx)
        · rw [xq,yq] at yx
          exact False.elim (yx.false)
      obtain ⟨xp,yq⟩ := ex
      subst x
      subst y
      have start : RunQuad p q (F.ray m) (F.ray u) ∧ 0<planarOrientation p q (between k) :=
        ⟨⟨s₁,s₂,s₃,s₄⟩,base ▸ firstSide⟩
      have prev (x) (xm : x∈wedgeOccupants A B c m.val) : x=q ∨ x=p := by
        rw [mi,first] at xm
        exact (mem_insert.mp xm).elim Or.inr (fun b=>Or.inl (mem_singleton.mp b))
      obtain ⟨quad,side,left,inside⟩ := F.run_quad_step gp sep ca no xinj outer three next pb qb zb qleft
        (qi.trans mi.symm) zi cap prev curr (Or.inl start)
      simpa only [if_pos base] using (show RunInterior p q (F.ray m) (F.ray u) (between k) from ⟨quad,side,left,inside⟩)
    · have lo' : i<k-1 := by omega
      have hi' : k-1<j := by omega
      obtain ⟨_,side,lt,_⟩ := ih (k-1) (by omega) lo' hi'
      obtain ⟨tb,ti⟩ := info (k-1) lo' hi'
      have earlier : wedgeIndex A c p<m.val := by change _<k-1;omega
      have prior (x) (xm : x∈wedgeOccupants A B c m.val) : x=between (k-1) ∨ x=p := by
        change x∈wedgeOccupants A B c (k-1) at xm
        exact Or.inl (by simpa [single _ lo' hi'] using xm)
      obtain ⟨quad,now,left,inside⟩ := F.run_quad_step gp sep ca no xinj outer three next pb tb zb lt
        ti zi cap prior curr (Or.inr ⟨earlier,side⟩)
      simpa only [if_neg base] using
        (show RunInterior p (between (k-1)) (F.ray m) (F.ray u) (between k) from ⟨quad,now,left,inside⟩)

end
end ConvexHoles.ForwardOrder
