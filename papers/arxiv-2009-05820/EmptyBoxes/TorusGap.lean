import EmptyBoxes.TorusConstruction

namespace EmptyBoxes
open Finset
noncomputable section

/-- Anchoring a grid of (n) equal arcs at a sample point makes that point an
endpoint. At most (n-1) of the open arcs can contain the remaining points. -/
theorem circle_gap {n : ℕ} (hn : 0<n) (P : Finset (Point 1)) (card : P.card=n) :
    ∃ B : TorusBox 1, B.EmptyOf P ∧ B.vol=1/(n:ℝ) := by
  classical
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨p,hp⟩ := card_pos.mp (card ▸ hn)
  let tag (x : Point 1) := ⌊(n:ℝ)*Int.fract (x 0-p 0)⌋₊
  have missing : ¬ range n ⊆ (P.erase p).image tag := by
    intro h
    have := (card_le_card h).trans card_image_le
    rw [card_range,card_erase_of_mem hp,card] at this
    omega
  obtain ⟨j,hj,miss⟩ := not_subset.mp missing
  have jlt : j<n := mem_range.mp hj
  have jr : (j:ℝ)+1 ≤ n := by exact_mod_cast jlt
  let a : Arc := ⟨p 0 + (j:ℝ)/n, 1/n,one_div_pos.mpr nr,
    (div_le_one nr).mpr (by exact_mod_cast hn)⟩
  let B : TorusBox 1 := fun _ => a
  refine ⟨B,?_,by simp [B,TorusBox.vol,a]⟩
  intro x hx h
  obtain ⟨k,lo,hi⟩ := h 0
  change p 0 + (j:ℝ)/n < x 0+k at lo
  change x 0+k < p 0 + (j:ℝ)/n + 1/n at hi
  have end_le : (j:ℝ)/n+1/n ≤ 1 := by rw [←add_div,div_le_one nr]; exact jr
  have a0 : 0 < x 0-p 0+k := by linarith [div_nonneg (Nat.cast_nonneg j) nr.le]
  have a1 : x 0-p 0+k < 1 := by linarith
  have fr : Int.fract (x 0-p 0) = x 0-p 0+k := by
    rw [←Int.fract_add_intCast (x 0-p 0) k]
    exact Int.fract_eq_self.mpr ⟨a0.le,a1⟩
  have diff : x ≠ p := by
    rintro rfl
    simp at fr
    linarith
  have tag_eq : tag x=j := by
    apply Nat.floor_eq_iff (mul_nonneg nr.le (Int.fract_nonneg _)) |>.mpr
    rw [fr]
    constructor
    · have := (div_lt_iff₀ nr).mp (show (j:ℝ)/n < x 0-p 0+k by linarith)
      linarith
    · have hi' : x 0-p 0+k < ((j:ℝ)+1)/n := by rw [add_div]; linarith
      linarith [(lt_div_iff₀ nr).mp hi']
  exact miss (mem_image.mpr ⟨x,mem_erase.mpr ⟨diff,hx⟩,tag_eq⟩)

theorem torus_dimension_one_lower {n : ℕ} (hn : 0<n) : 1/(n:ℝ) ≤ minTorusDispersion 1 n := by
  let grid (i : Fin n) : Point 1 := fun _ => (i:ℝ)/n
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have inj : Function.Injective grid := by
    intro i j e
    have v := congrFun e 0
    change (i:ℝ)/n=(j:ℝ)/n at v
    exact Fin.ext (by exact_mod_cast (div_left_inj' nr.ne').mp v)
  let P := univ.image grid
  apply le_csInf
  · refine ⟨torusDispersion P,P,?_,?_,rfl⟩
    · simp [P,card_image_of_injective _ inj]
    · rintro x hx i
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact ⟨div_nonneg (Nat.cast_nonneg _) nr.le,(div_lt_one nr).mpr (by exact_mod_cast j.isLt)⟩
  · rintro _ ⟨Q,sz,_,rfl⟩
    obtain ⟨B,empty,vol⟩ := circle_gap hn Q sz
    exact vol ▸ torusVolume_le empty

/-- Equally spaced points attain the one-dimensional circular gap bound. -/
theorem torus_dimension_one {n : ℕ} (hn : 0<n) : minTorusDispersion 1 n = 1/(n:ℝ) := by
  classical
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  let grid (i : Fin n) : Point 1 := fun _ => (i:ℝ)/n
  let P := univ.image grid
  apply le_antisymm _ (torus_dimension_one_lower hn)
  apply torus_min_le (by decide) P (card_image_le.trans (by simp))
    (fun x hx => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact fun _ => ⟨div_nonneg (Nat.cast_nonneg _) nr.le,(div_lt_one nr).mpr (by exact_mod_cast j.isLt)⟩)
    (by positivity)
  intro B emp
  by_contra! large
  let a := B 0
  have len : 1/(n:ℝ)<a.len := by simpa [TorusBox.vol,a] using large
  let k := ⌊(n:ℝ)*a.start⌋+1
  have kl : (n:ℝ)*a.start < (k:ℝ) := by simp [k]
  have kh : (k:ℝ) ≤ (n:ℝ)*a.start+1 := by simpa [k] using add_le_add_left (Int.floor_le ((n:ℝ)*a.start)) 1
  have nz : (0:ℤ)<n := by exact_mod_cast hn
  have rem0 := Int.emod_nonneg k nz.ne'
  have remn := Int.emod_lt_of_pos k nz
  let j : Fin n := ⟨(k%n).toNat,by omega⟩
  have castj : (j:ℝ) = ((k%n:ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg rem0
  have split : (k:ℝ) = j + (n:ℝ)*((k/n:ℤ):ℝ) := by
    rw [castj]
    exact_mod_cast (Int.emod_add_mul_ediv k n).symm
  have hg : grid j ∈ P := mem_image_of_mem _ (mem_univ _)
  apply emp _ hg
  intro i
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  refine ⟨k/n, ?_,?_⟩
  · change a.start < (j:ℝ)/n + ((k/n:ℤ):ℝ)
    have h := (lt_div_iff₀ nr).mpr (show a.start*n < (k:ℝ) by linarith)
    rw [split,add_div,mul_div_cancel_left₀ _ nr.ne'] at h
    exact h
  · change (j:ℝ)/n + ((k/n:ℤ):ℝ) < a.start+a.len
    have h : (k:ℝ)/n ≤ a.start+1/n := (div_le_iff₀ nr).mpr (by field_simp [nr.ne']; nlinarith)
    rw [split,add_div,mul_div_cancel_left₀ _ nr.ne'] at h
    linarith

/-- Proposition 8's printed right-hand side vanishes in dimension one. -/
theorem proposition8_false_in_dimension_one {n : ℕ} (hn : 0<n) :
    ¬ minTorusDispersion 1 n ≤ 32000*(Real.exp 1/2)^1*(1:ℝ)^3*Real.log 1/n := by
  rw [torus_dimension_one hn]
  simp [hn.ne']

end
end EmptyBoxes
