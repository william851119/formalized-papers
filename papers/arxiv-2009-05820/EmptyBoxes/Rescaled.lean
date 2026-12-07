import EmptyBoxes.Translated
import EmptyBoxes.VolumeSubset
import EmptyBoxes.Padding

namespace EmptyBoxes
open Finset
open scoped Classical
noncomputable section

def expandInset {d : ℕ} (p : Fin d → ℕ) (y : Point d) (i : Fin d) :=
  (y i-1/(p i:ℝ))/(1-1/(p i:ℝ))

def rescaledPoints {d : ℕ} (p : Fin d → ℕ) (P : Finset (Point d)) :=
  ((translatedPoints p P).image (expandInset p)).filter inCube

/-- The second stage in the proof of Theorem 2. Restrict the translated
points to the inset cube, then expand that cube to the full unit cube. -/
theorem second_stage_explicit {d n : ℕ} (hd : 0<d) (hn : 0<n) (p : Fin d → ℕ)
    (prime : ∀ i,(p i).Prime) (large : ∀ i,2*d+1<p i) (P : Finset (Point d))
    (hits : ∀ G : GoodPair p n, ∃ x∈P,G.Mem x) :
    let Q := rescaledPoints p P
    Q.card≤(d+1)*P.card ∧ (∀ x∈Q,inCube x) ∧ dispersion Q≤2/(n:ℝ) := by
  let T := translatedPoints p P
  obtain ⟨num,hit⟩ := translated_hitting hd p prime large P hits
  let c (i : Fin d) := 1/(p i:ℝ)
  let w (i : Fin d) := 1-c i
  have cp (i : Fin d) : 0<c i := by dsimp [c]; exact one_div_pos.mpr (by exact_mod_cast (prime i).pos)
  have wp (i : Fin d) : 0<w i := by
    have pi := large i
    dsimp [w,c]; rw [sub_pos,div_lt_one (by exact_mod_cast (prime i).pos)]
    exact_mod_cast (show 1<p i by omega)
  let embed (x : Point d) (i : Fin d) := c i+w i*x i
  let stretch (y : Point d) (i : Fin d) := (y i-c i)/w i
  let Q := (T.image stretch).filter inCube
  change Q.card≤(d+1)*P.card ∧ (∀ x∈Q,inCube x) ∧ dispersion Q≤2/(n:ℝ)
  refine ⟨(card_filter_le ..).trans (card_image_le.trans num),
    fun _ h => (mem_filter.mp h).2,dispersion_le (by positivity) ?_⟩
  intro B unit empty
  by_contra! big
  let C : Box d := ⟨embed B.lo,embed B.hi⟩
  have left (i : Fin d) : c i≤C.lo i := by
    dsimp [C,embed]; linarith [mul_nonneg (wp i).le (unit i).1]
  have uC : C.InUnit := by
    intro i
    refine ⟨(cp i).le.trans (left i),?_,?_⟩
    · dsimp only [C,embed]
      linarith [mul_lt_mul_of_pos_left (unit i).2.1 (wp i)]
    · have upper := mul_le_mul_of_nonneg_left (unit i).2.2 (wp i).le
      dsimp [C,embed]
      change w i*B.hi i≤w i*1 at upper
      dsimp [w] at upper ⊢
      linarith
  have vol : C.vol=(∏ i,w i)*B.vol := by
    have side (i : Fin d) : C.hi i-C.lo i=w i*(B.hi i-B.lo i) := by dsimp [C,embed]; ring
    simp only [Box.vol,side,prod_mul_distrib]
  have half : (1/2:ℝ)≤∏ i,w i := (prime_product_bounds hd p large).2
  have target : 1/(n:ℝ)≤C.vol := by
    rw [vol]
    rw [show 2/(n:ℝ)=2*(1/(n:ℝ)) by ring] at big
    nlinarith only [big,mul_le_mul_of_nonneg_right half (B.volume_pos unit).le]
  obtain ⟨A,uA,lo,vA,sub⟩ := subbox_of_volume hd C uC (one_div_pos.mpr (by exact_mod_cast hn)) target
  obtain ⟨y,hy,hA⟩ := hit A uA (fun i => lo ▸ left i) vA
  have inside := sub y hA
  have yB : B.Contains (stretch y) := by
    intro i
    obtain ⟨l,h⟩ := inside i
    refine ⟨(lt_div_iff₀ (wp i)).mpr ?_,(div_lt_iff₀ (wp i)).mpr ?_⟩
    · change c i+w i*B.lo i < y i at l
      linarith
    · change y i<c i+w i*B.hi i at h
      linarith
  have unitY : inCube (stretch y) := fun i =>
    ⟨(unit i).1.trans (yB i).1.le,(yB i).2.le.trans (unit i).2.2⟩
  exact empty (stretch y) (mem_filter.mpr ⟨mem_image_of_mem _ hy,unitY⟩) yB

theorem second_stage {d n : ℕ} (hd : 0<d) (hn : 0<n) (p : Fin d → ℕ)
    (prime : ∀ i,(p i).Prime) (large : ∀ i,2*d+1<p i) (P : Finset (Point d))
    (hits : ∀ G : GoodPair p n, ∃ x∈P,G.Mem x) :
    ∃ Q : Finset (Point d), Q.card≤(d+1)*P.card ∧ (∀ x∈Q,inCube x) ∧ dispersion Q≤2/(n:ℝ) :=
  ⟨_,second_stage_explicit hd hn p prime large P hits⟩

end
end EmptyBoxes
