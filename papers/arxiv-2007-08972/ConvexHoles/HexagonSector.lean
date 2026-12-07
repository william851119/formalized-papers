import ConvexHoles.PolygonSector
import ConvexHoles.ExposedPair
import ConvexHoles.HexagonLayers

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Counterclockwise cyclic order of the vertices, specified independently
of which vertex is chosen as the beginning of the cyclic list. -/
def PositiveTurns {n : ℕ} (p : Fin n → Pt) : Prop :=
  ∀ i j k,i<j → j<k → 0<planarOrientation (p i) (p j) (p k)

theorem edge_vertex {A : Finset Pt} {a b : Pt} (aA : a∈A)
    (ne : a≠b) (f : Pt →ᵃ[ℝ] ℝ) (fa : f a=0) (fb : f b=0)
    (side : ∀x∈A,x≠a → x≠b → 0<f x) :
    a∈(convexHull ℝ (A:Set Pt)).extremePoints ℝ := by
  by_contra no
  obtain ⟨z,za,high⟩ := inner_has_positive_height aA no ne (-f) (by simp [fa]) (by simp [fb])
    (fun z h eq => by
      by_contra! bad
      exact (side z h bad.1 bad.2).ne' (by simpa using eq))
  have low : f z<0 := by simpa using high
  by_cases ea : z=a
  · exact low.ne (ea ▸ fa)
  by_cases eb : z=b
  · exact low.ne (eb ▸ fb)
  exact low.asymm (side z za ea eb)

/-- Positivity of all triples in cyclic order verifies convex position. -/
theorem convex_of_positive_turns {n : ℕ} (size : 2≤n) (p : Fin n → Pt)
    (inj : Function.Injective p) (turns : PositiveTurns p) : ConvexPosition (univ.image p) := by
  let S := univ.image p
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  let a : Fin n := ⟨i.val-1,by omega⟩
  let b : Fin n := ⟨i.val-1+1,by by_cases t : i.val=0 <;> omega⟩
  have ab : a<b := by change a.val < b.val; dsimp [a,b]; omega
  have h {y} (hy : y∈S) (ya : y≠p a) (yb : y≠p b) : 0<planarOrientation (p a) (p b) y := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have ja : j.val≠a.val := fun e => ya (congrArg p (Fin.ext e))
    have jb : j.val≠b.val := fun e => yb (congrArg p (Fin.ext e))
    by_cases left : j<a
    · exact (orientation_cyclic (p j) (p a) (p b)) ▸ turns j a b left ab
    · have right : b<j := by change b.val<j.val; change ¬j.val<a.val at left; dsimp [a,b] at *; omega
      exact turns a b j ab right
  let f := orientationHeight (p a) (p b)
  have fa : f (p a)=0 := by simp [f]
  have fb : f (p b)=0 := by simp [f]
  by_cases first : i.val=0
  · have eq : i=a := Fin.ext (by dsimp [a]; omega)
    rw [eq]
    apply edge_vertex (mem_image_of_mem p (mem_univ a)) (inj.ne ab.ne) f fa fb
    exact fun z hz za zb => by simpa [f] using h hz za zb
  · have eq : i=b := Fin.ext (by dsimp [b]; omega)
    rw [eq]
    apply edge_vertex (mem_image_of_mem p (mem_univ b)) (inj.ne ab.ne.symm) f fb fa
    exact fun z hz zb za => by simpa [f] using h hz za zb

private theorem positive_middle (a b c d q : Pt)
    (abc : 0<planarOrientation a b c) (acd : 0<planarOrientation a c d)
    (abd : 0<planarOrientation a b d) (abq : 0<planarOrientation a b q)
    (adq : 0<planarOrientation a d q) : 0<planarOrientation a c q := by
  have eq : planarOrientation a b d*planarOrientation a c q =
      planarOrientation a c d*planarOrientation a b q+planarOrientation a b c*planarOrientation a d q := by
    unfold planarOrientation
    ring
  exact pos_of_mul_pos_right (eq ▸ add_pos (mul_pos acd abq) (mul_pos abc adq)) abd.le

/-- After placing q outside the closing edge of a counterclockwise
pentagon, the two adjacent side tests imply the correct sign for all
ten lines between its vertices (Valtr, Observation 2). -/
theorem pentagon_sector_signs {p : Fin 5 → Pt} (turns : PositiveTurns p) {q : Pt}
    (sector : q∈quadrilateralSector (p 0) (p 1) (p 3) (p 4)) :
    ∀i j : Fin 5,i<j → 0<planarOrientation (p i) (p j) q := by
  obtain ⟨a1,a4,ae⟩ := sector
  have get {a b c d : Fin 5} (ab : a<b) (bc : b<c) (cd : c<d)
      (h : q∈quadrilateralSector (p a) (p b) (p c) (p d)) :=
    sector_remaining (turns _ _ _ ab bc) (turns _ _ _ ab (bc.trans cd))
      (turns _ _ _ (ab.trans bc) cd) (turns _ _ _ bc cd) h
  obtain ⟨a3,b3,b4⟩ := get (a:=0) (b:=1) (c:=3) (d:=4) (by decide) (by decide) (by decide) ⟨a1,a4,ae⟩
  have a2 := positive_middle (p 0) (p 1) (p 2) (p 3) q
    (turns _ _ _ (by decide) (by decide)) (turns _ _ _ (by decide) (by decide))
    (turns _ _ _ (by decide) (by decide)) a1 a3
  have c4 : 0<planarOrientation (p 2) (p 4) q := by
    have id : planarOrientation (p 1) (p 3) (p 4)*planarOrientation (p 2) (p 4) q =
        planarOrientation (p 2) (p 3) (p 4)*planarOrientation (p 1) (p 4) q +
        planarOrientation (p 1) (p 2) (p 4)*planarOrientation (p 3) (p 4) q := by unfold planarOrientation; ring
    exact pos_of_mul_pos_right (id ▸ add_pos (mul_pos (turns _ _ _ (by decide) (by decide)) b4)
      (mul_pos (turns _ _ _ (by decide) (by decide)) ae)) (turns _ _ _ (by decide) (by decide)).le
  obtain ⟨_,b2,_⟩ := get (a:=0) (b:=1) (c:=2) (d:=4) (by decide) (by decide) (by decide) ⟨a1,a4,c4⟩
  obtain ⟨_,c3,_⟩ := get (a:=0) (b:=2) (c:=3) (d:=4) (by decide) (by decide) (by decide) ⟨a2,a4,ae⟩
  intro i j ij
  fin_cases i <;> fin_cases j <;> first | assumption | (exfalso; revert ij; decide)

/-- Valtr's Observation 2. An ambient point in this sector of a genuine
five-hole forces a six-hole in the original configuration. -/
theorem six_hole_of_pentagon_sector {V : Finset Pt} (gp : GeneralPosition V)
    (p : Fin 5 ↪ Pt) (turns : PositiveTurns p) (hole : IsHole V (univ.image p))
    {q : Pt} (qv : q∈V) (sector : q∈quadrilateralSector (p 0) (p 1) (p 3) (p 4)) :
    ∃H : Finset Pt,H.card=6 ∧ IsHole V H := by
  let H := univ.image p
  have signs := pentagon_sector_signs turns sector
  have neq (i : Fin 5) : q≠p i := by
    intro eq
    by_cases first : i=0
    · subst i
      have s := signs 0 1 (by decide)
      simp [eq] at s
    · have s := signs 0 i (Fin.pos_iff_ne_zero.mpr first)
      simp [eq] at s
  have out : q∉H := by
    intro member
    obtain ⟨i,_,e⟩ := mem_image.mp member
    exact neq i e.symm
  let v : Fin 6 → Pt := Fin.lastCases q (fun i => p i)
  have vi : Function.Injective v := by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · intro _; rfl
    · rename_i j
      exact fun eq => False.elim (neq j (by simpa only [v,Fin.lastCases_last,Fin.lastCases_castSucc] using eq))
    · rename_i i
      exact fun eq => False.elim (neq i (by simpa only [v,Fin.lastCases_last,Fin.lastCases_castSucc] using eq.symm))
    · rename_i i j
      exact fun eq => congrArg Fin.castSucc (p.injective (by simpa [v] using eq))
  have order : PositiveTurns v := by
    intro i j k ij jk
    have ij' : i.val<j.val := ij
    have jk' : j.val<k.val := jk
    let a : Fin 5 := ⟨i.val,by omega⟩
    let b : Fin 5 := ⟨j.val,by omega⟩
    have ai : a.castSucc=i := Fin.ext rfl
    have bj : b.castSucc=j := Fin.ext rfl
    rw [←ai,←bj]
    by_cases last : k.val=5
    · have kl : k=Fin.last 5 := Fin.ext last
      simpa only [v,kl,Fin.lastCases_last,Fin.lastCases_castSucc] using signs a b ij'
    · let c : Fin 5 := ⟨k.val,by omega⟩
      have ck : c.castSucc=k := Fin.ext rfl
      rw [←ck]
      simpa [v] using turns a b c ij' jk'
  have image : univ.image v=insert q H := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      induction i using Fin.lastCases with
      | last => apply mem_insert.mpr; left; exact Fin.lastCases_last ..
      | cast i => exact mem_insert_of_mem (by simp [v,H])
    · intro h
      rcases mem_insert.mp h with rfl|old
      · exact mem_image.mpr ⟨Fin.last 5,mem_univ _,Fin.lastCases_last ..⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp old
        exact mem_image.mpr ⟨i.castSucc,mem_univ _,by simp [v]⟩
  have cv := convex_of_positive_turns (by decide) v vi order
  rw [image] at cv
  obtain ⟨y,_,yh,new,_⟩ := extend_hole gp hole qv out cv
  refine ⟨insert y H,?_,new⟩
  rw [card_insert_of_notMem yh]
  simp [card_image_of_injective _ p.injective]

end
end ConvexHoles.Hexagon
