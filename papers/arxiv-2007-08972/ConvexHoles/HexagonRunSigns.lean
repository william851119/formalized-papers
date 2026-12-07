import ConvexHoles.HexagonPentagonCore

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- A line through a marked interior point and another configuration
point has vertices of its hull strictly on both sides. General position
allows the second configuration point to be a vertex of the hull. -/
theorem hull_straddles {V Q : Finset Pt} (gp : GeneralPosition V) (qv : Q⊆V) {d x : Pt}
    (dv : d∈V) (xv : x∈V) (dx : d≠x) (dq : d∉Q) (inside : d∈convexHull ℝ (Q:Set Pt)) :
    (∃p∈Q,planarOrientation d p x<0) ∧ ∃p∈Q,0<planarOrientation d p x := by
  let F := orientationHeight d x
  have dmem : d∈insert d Q := mem_insert_self ..
  have inner : d∉(convexHull ℝ (↑(insert d Q):Set Pt)).extremePoints ℝ := by
    rw [extreme_iff_not_in_erase dmem,erase_insert dq]; exact not_not.mpr inside
  have z (p) (pm : p∈insert d Q) (eq : F p=0) : p=d ∨ p=x := by
    by_contra! none
    have pv := insert_subset dv qv pm
    exact orientation_nonzero gp dv xv pv dx none.1.symm none.2.symm (by simpa [F] using eq)
  obtain ⟨a,am,ap⟩ := inner_has_positive_height dmem inner dx F (by simp [F]) (by simp [F]) z
  obtain ⟨b,bm,bn⟩ := inner_has_positive_height dmem inner dx (-F) (by simp [F]) (by simp [F])
    (fun p hp eq => z p hp (by simpa using eq))
  have aa : a≠d := by intro eq; simp [eq,F] at ap
  have bb : b≠d := by intro eq; simp [eq,F] at bn
  refine ⟨⟨a,(mem_insert.mp am).resolve_left aa,?_⟩,b,(mem_insert.mp bm).resolve_left bb,?_⟩
  · rw [orientation_swap]; exact neg_neg_of_pos (by simpa [F] using ap)
  · rw [orientation_swap]; simpa [F] using bn

private theorem nonneg_triangle {s : ℝ} {d x u v p : Pt}
    (uok : 0≤sArea s d u x) (vok : 0≤sArea s d v x)
    (inside : p∈convexHull ℝ ({d,u,v}:Set Pt)) : 0≤sArea s d p x := by
  let F : Pt →ᵃ[ℝ] ℝ := (-s) • orientationHeight d x
  have value (y) : F y=sArea s d y x := by
    change -s*orientationHeight d x y=_
    rw [orientationHeight_apply]
    unfold sArea planarOrientation; ring
  have sub : ({d,u,v}:Set Pt)⊆F ⁻¹' Set.Ici 0 := by
    intro y h
    change 0≤F y
    rw [value]
    rcases h with rfl|rfl|eq
    · simp [sArea,planarOrientation]
    · exact uok
    · exact (Set.mem_singleton_iff.mp eq) ▸ vok
  exact value p ▸ (show 0≤F p from convexHull_min sub ((convex_Ici _).affine_preimage F) inside)

/-- A point missed by the first four radial triangles lies strictly
before the initial ray whenever the five apexes straddle its line. The
last triangle may contain the point if it is exactly its fifth apex. -/
theorem first_side {s : ℝ} {d x : Pt} (p : Fin 6→Pt) (q : Fin 5→Pt)
    (tri : ∀i : Fin 5,q i∈convexHull ℝ ({d,p i.castSucc,p i.succ}:Set Pt))
    (mixed : ∃i, sArea s d (q i) x<0) (nonzero : ∀i : Fin 5,sArea s d (p i.castSucc) x≠0)
    (miss : ∀i : Fin 4,¬(0<sArea s d (p i.castSucc.castSucc) x ∧ sArea s d (p i.castSucc.succ) x<0))
    (last : (¬(0<sArea s d (p 4) x ∧ sArea s d (p 5) x<0)) ∨ q 4=x) :
    sArea s d (p 0) x<0 := by
  by_contra! first
  have init : 0<sArea s d (p 0) x := lt_of_le_of_ne first (nonzero 0).symm
  have advance (i : Fin 4) (a : 0<sArea s d (p i.castSucc.castSucc) x) : 0<sArea s d (p i.castSucc.succ) x :=
    lt_of_le_of_ne (le_of_not_gt (fun neg => miss i ⟨a,neg⟩)) (nonzero i.succ).symm
  have h₁ := advance 0 init
  have h₂ := advance 1 h₁
  have h₃ := advance 2 h₂
  have h₄ := advance 3 h₃
  obtain ⟨i,low⟩ := mixed
  have bound : 0≤sArea s d (q i) x := by
    fin_cases i
    · exact nonneg_triangle init.le h₁.le (tri 0)
    · exact nonneg_triangle h₁.le h₂.le (tri 1)
    · exact nonneg_triangle h₂.le h₃.le (tri 2)
    · exact nonneg_triangle h₃.le h₄.le (tri 3)
    · rcases last with absent|eq
      · exact nonneg_triangle h₄.le (le_of_not_gt (fun neg => absent ⟨h₄,neg⟩)) (tri 4)
      · change 0≤sArea s d (q 4) x; rw [eq]; simp [sArea]
  exact low.not_ge bound

end
end ConvexHoles.Hexagon
