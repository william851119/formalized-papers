import EmptyBoxes.Torus

namespace EmptyBoxes
open Real Finset
noncomputable section

private theorem torus_nonneg {d : ℕ} (P : Finset (Point d)) : 0 ≤ torusDispersion P := by
  let S := {v : ℝ | ∃ B : TorusBox d, B.EmptyOf P ∧ B.vol=v}
  change 0≤sSup S
  rcases S.eq_empty_or_nonempty with e|h
  · simp [e]
  · obtain ⟨v,B,emp,rfl⟩ := h
    exact B.volume_pos.le.trans (torusVolume_le emp)

/-- Extra distinct representatives can be inserted without increasing dispersion. -/
theorem torus_min_le {d n : ℕ} (hd : 0 < d) (P : Finset (Point d))
    (sz : P.card ≤ n) (unit : ∀ x ∈ P, torusPoint x) {C : ℝ} (hc : 0≤C)
    (cap : ∀ B : TorusBox d, B.EmptyOf P → B.vol ≤ C) : minTorusDispersion d n ≤ C := by
  have pad (m : ℕ) : ∃ Q : Finset (Point d), P ⊆ Q ∧ Q.card=P.card+m ∧ ∀ x∈Q,torusPoint x := by
    induction m with
    | zero => exact ⟨P,Subset.rfl,by simp,unit⟩
    | succ m ih =>
      obtain ⟨Q,sub,size,cube⟩ := ih
      let i : Fin d := ⟨0,hd⟩
      obtain ⟨t,ht,new⟩ := (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).exists_notMem_finset
        (Q.image (fun x => x i))
      let x : Point d := fun _ => t
      have fresh : x∉Q := fun hx => new (mem_image.mpr ⟨x,hx,rfl⟩)
      refine ⟨insert x Q,sub.trans (subset_insert _ _),by simp [fresh,size,Nat.add_assoc],?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact fun _ => ⟨ht.1.le,ht.2⟩
      · exact cube y hy
  obtain ⟨Q,sub,qcard,qunit⟩ := pad (n-P.card)
  apply le_trans (b:=torusDispersion Q)
  · apply csInf_le
    · refine ⟨0,?_⟩
      rintro v ⟨S,_,_,rfl⟩
      exact torus_nonneg S
    · exact ⟨Q,by omega,qunit,rfl⟩
  · let V := {v : ℝ | ∃ B : TorusBox d, B.EmptyOf Q ∧ B.vol=v}
    change sSup V ≤ C
    rcases V.eq_empty_or_nonempty with e|h
    · simpa [e] using hc
    · apply csSup_le h
      rintro _ ⟨B,emp,rfl⟩
      exact cap B (fun x hx => emp x (sub hx))

/-- Project a cube configuration into the flat two-torus. Unwrapping at the
origin keeps at least half the length in each coordinate. -/
theorem torus_projection {n : ℕ} (P : Finset (Point 3)) (sz : P.card ≤ n) {C : ℝ}
    (hc : 0 ≤ C) (bound : dispersion P ≤ C) : minTorusDispersion 2 n ≤ 4*C := by
  let project (p : Point 3) : Point 2 := fun i => Int.fract (p (i.castLE (by decide)))
  let Q := P.image project
  apply torus_min_le (by decide) Q (card_image_le.trans sz)
    (fun x hx => by obtain ⟨p,_,rfl⟩ := mem_image.mp hx; exact fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    (by positivity)
  intro B hB
  choose lo hi hlo width hhi length incl using fun i => (B i).unwrap 0
  let b : Box 3 := ⟨![lo 0,lo 1,0],![hi 0,hi 1,1]⟩
  have cube : b.InUnit := by
    intro i
    fin_cases i <;> simp [b] <;> exact ⟨hlo _,width _,hhi _⟩
  have emp : b.EmptyOf P := by
    intro x hx hin
    apply hB (project x) (mem_image_of_mem project hx)
    intro i
    apply ((B i).contains_fract _).mpr
    have h := hin (i.castLE (by decide : 2≤3))
    apply (show ∀ y, lo i < y → y < hi i → (B i).Contains y from
      fun y l u => by simpa using incl i y l u)
    · fin_cases i <;> exact h.1
    · fin_cases i <;> exact h.2
  have hb := (volume_le_dispersion cube emp).trans bound
  have w (i : Fin 2) : (B i).len/2 ≤ hi i-lo i := by
    rw [length]
    nlinarith [mul_le_mul_of_nonneg_left ((B i).retained_half (Int.fract (0-(B i).start))) (B i).pos.le]
  have mult := mul_le_mul (w 0) (w 1) (div_nonneg (B 1).pos.le (by norm_num)) (sub_nonneg.mpr (width 0).le)
  simp [Box.vol,b,Fin.prod_univ_succ] at hb
  simp only [TorusBox.vol,Fin.prod_univ_two]
  nlinarith

/-- A family of equally spaced diagonal translates, canonically reduced modulo one. -/
def torusShifts {d : ℕ} (P : Finset (Point d)) : Finset (Point d) :=
  ((range d) ×ˢ P).image (fun z i => Int.fract (z.2 i+(z.1:ℝ)/d))

theorem shifted_bound {d n : ℕ} (hd : 0<d) (P : Finset (Point d)) (size : d*P.card ≤ n)
    {C K : ℝ} (hc : 0≤C) (hk : 0<K) (bound : dispersion P≤C)
    (cut : ∀ B : TorusBox d, ∃ r ∈ range d, K ≤ exp (∑ i, (B i).loss (r/d))) :
    minTorusDispersion d n ≤ C/K := by
  let Q := torusShifts P
  have sz : Q.card ≤ n := (card_image_le.trans (by simpa only [card_product,card_range] using size))
  apply torus_min_le hd Q sz
    (fun x hx => by obtain ⟨z,_,rfl⟩ := mem_image.mp hx; exact fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    (div_nonneg hc hk.le)
  intro B emp
  obtain ⟨r,hr,loss⟩ := cut B
  obtain ⟨b,unit,vol,incl⟩ := B.unwrap (r/d)
  have empty : b.EmptyOf P := by
    intro x hx inside
    exact emp _ (mem_image.mpr ⟨(r,x),mem_product.mpr ⟨hr,hx⟩,rfl⟩) (incl x inside)
  apply (le_div_iff₀ hk).mpr
  exact (mul_le_mul_of_nonneg_left loss B.volume_pos.le).trans (vol ▸ (volume_le_dispersion unit empty).trans bound)

end
end EmptyBoxes
