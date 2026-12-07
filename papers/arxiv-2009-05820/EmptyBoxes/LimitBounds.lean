import EmptyBoxes.UpperTheorem
import EmptyBoxes.Slabs
import Mathlib.Algebra.BigOperators.Fin

namespace EmptyBoxes
open Finset Set Filter
open scoped Topology Classical
noncomputable section

/-- Project a hitting set to fewer coordinates. An empty box in the
projection lifts to an empty box with the same volume. -/
theorem projected_dispersion {d k : ℕ} (P : Finset (Point (d+k))) :
    dispersion (P.image (fun x => fun i : Fin d => x (Fin.castAdd k i))) ≤ dispersion P := by
  classical
  apply dispersion_le (dispersion_nonneg P)
  intro b valid empty
  let large : Box (d+k) := ⟨Fin.addCases b.lo (fun _ => 0),Fin.addCases b.hi (fun _ => 1)⟩
  have unit : large.InUnit := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [large] using valid j
    · simp [large]
  have clear : large.EmptyOf P := by
    intro x hx inside
    apply empty (fun i => x (Fin.castAdd k i)) (mem_image_of_mem _ hx)
    intro i
    simpa [large] using inside (Fin.castAdd k i)
  have same : large.vol=b.vol := by simp [Box.vol,large,Fin.prod_univ_add]
  exact same ▸ volume_le_dispersion unit clear

/-- Theorem 2 in dimension d+3 also supplies a finite upper bound
for the scaled dispersion in dimensions one and two. -/
theorem scaled_dispersion_bounded {d : ℕ} (hd : 0<d) :
    BddAbove (Set.range (fun n : ℕ => ((n:ℝ)+1)*minDispersion d n)) := by
  classical
  let K := (8000:ℝ)*((d+3:ℕ):ℝ)^2*Real.log (d+3:ℕ)
  have kp : 0≤K := by dsimp [K]; positivity
  refine ⟨max 1 (2*K),?_⟩
  rintro _ ⟨n,rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [Nat.cast_zero,zero_add,one_mul]
    have bound : dispersion (∅:Finset (Point d))≤1 := dispersion_le zero_le_one (fun b u _ => b.volume_le_one u)
    exact ((minDispersion_le_set ∅ rfl (by simp)).trans bound).trans (le_max_left ..)
  · obtain ⟨P,size,unit,cap⟩ := theorem2 (d:=d+3) (by omega) hn
    let proj (x : Point (d+3)) (i : Fin d) := x (Fin.castAdd 3 i)
    let Q := P.image proj
    have qunit (x) (h : x∈Q) : inCube x := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact fun i => unit z hz (Fin.castAdd 3 i)
    have upper : minDispersion d n≤dispersion P :=
      (minDispersion_le_of_card_le hd (card_image_le.trans size) qunit).trans (projected_dispersion P)
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have bound : minDispersion d n*(n:ℝ)≤K := (le_div_iff₀ np).mp (upper.trans cap)
    apply le_trans _ (le_max_right _ (2*K))
    have one : (1:ℝ)≤n := by exact_mod_cast hn
    nlinarith only [bound,mul_le_mul_of_nonneg_right one (minDispersion_nonneg d n)]

/-- The limit c_d in the introduction, derived from equal-width
slabs and the construction in Theorem 2. -/
theorem dispersion_limit {d : ℕ} (hd : 0<d) :
    Tendsto (fun n : ℕ => (n:ℝ)*minDispersion d n) atTop (𝓝 (asymptoticDispersion d)) :=
  limit_from_slabs (fun _ _ _ hk cap => slab_transfer hd hk cap) (scaled_dispersion_bounded hd)

end
end EmptyBoxes
