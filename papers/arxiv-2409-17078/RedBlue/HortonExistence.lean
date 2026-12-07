import RedBlue.HortonExistencePosition
import RedBlue.HortonExistenceShift

namespace RedBlue
open ConvexHoles Finset
open scoped Classical
noncomputable section

private def interleave {n : ℕ} (X : Fin ((n+1)/2) → Point) (Y : Fin (n/2) → Point)
    (i : Fin n) : Point :=
  if even : i.val%2=0 then X ⟨i.val/2,by have := i.isLt; omega⟩
  else Y ⟨i.val/2,by have := i.isLt; omega⟩

private theorem interleave_even {n : ℕ} (X : Fin ((n+1)/2) → Point) (Y : Fin (n/2) → Point) :
    interleave X Y ∘ evenPosition = X := by
  funext i
  change (if h : (2*i.val)%2=0 then X _ else Y _) = X i
  rw [dif_pos (by omega)]
  apply congrArg X
  apply Fin.ext
  change 2*i.val/2=i.val
  omega

private theorem interleave_odd {n : ℕ} (X : Fin ((n+1)/2) → Point) (Y : Fin (n/2) → Point) :
    interleave X Y ∘ oddPosition = Y := by
  funext i
  change (if h : (2*i.val+1)%2=0 then X _ else Y _) = Y i
  rw [dif_neg (by omega)]
  apply congrArg Y
  apply Fin.ext
  change (2*i.val+1)/2=i.val
  omega

/-- The recursively alternating Horton construction can be carried out at
any finite list of prescribed, strictly increasing horizontal coordinates. -/
theorem horton_at_abscissae (n : ℕ) (x : Fin n→ℝ) (ordered : StrictMono x) :
    ∃ H : Fin n→Point, (∀ i, H i 0=x i) ∧ PlanarHorton H ∧ GeneralPosition (univ.image H) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤2
    · let H (i : Fin n) : Point := WithLp.toLp 2 ![x i,0]
      have hH : PlanarHorton H := PlanarHorton.small H small ordered
      exact ⟨H,fun _ => rfl,hH,horton_generalPosition hH⟩
    · let E := @evenPosition n
      let O := @oddPosition n
      have em : StrictMono (x ∘ E) := by
        intro i j ij
        apply ordered
        change 2*i.val<2*j.val
        omega
      have om : StrictMono (x ∘ O) := by
        intro i j ij
        apply ordered
        change 2*i.val+1<2*j.val+1
        omega
      obtain ⟨X,hx,hX,_⟩ := ih ((n+1)/2) (by omega) (x ∘ E) em
      obtain ⟨Y,hy,hY,_⟩ := ih (n/2) (by omega) (x ∘ O) om
      obtain ⟨t,sep⟩ := exists_raise_deepBelow X Y (fun i j ij => by simpa only [hx] using em ij)
        (fun i j ij => by simpa only [hy] using om ij)
      let Z := raisePoint t ∘ Y
      let H := @interleave n X Z
      have ev : H ∘ E=X := interleave_even X Z
      have od : H ∘ O=Z := interleave_odd X Z
      have hxH (i : Fin n) : H i 0=x i := by
        rcases even_or_odd_position i with ⟨j,rfl⟩|⟨j,rfl⟩
        · change ((H∘E) j) 0 = (x∘E) j
          rw [ev,hx]
        · change ((H∘O) j) 0 = (x∘O) j
          rw [od]
          exact hy j
      have Hhorton : PlanarHorton H := by
        apply PlanarHorton.split H (by omega) (fun i j ij => by simpa only [hxH] using ordered ij)
        · exact ev ▸ hX
        · exact od ▸ raisePoint_horton hY t
        · exact Or.inl (ev ▸ od ▸ sep)
      exact ⟨H,hxH,Hhorton,horton_generalPosition Hhorton⟩

theorem exists_planar_horton (n : ℕ) : ∃ H : Fin n→Point, PlanarHorton H ∧ GeneralPosition (univ.image H) := by
  obtain ⟨H,_,hon,gp⟩ := horton_at_abscissae n (fun i => (i.val:ℝ)) (by
    intro i j ij
    change (i.val : ℝ)<j.val
    exact_mod_cast (show i.val<j.val from ij))
  exact ⟨H,hon,gp⟩

end
end RedBlue
