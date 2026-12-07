import AlmostNets.SampledNet
import AlmostNets.SmallGrid

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

theorem root_box_mem {q d : ℕ} (B : BasicBox q d) (level : B.level=0) (x : Point d) (hc : HalfOpenCube x) :
    x∈B.carrier := by
  intro j
  have e : B.depth j=0 := Nat.le_zero.mp ((depth_le_level B j).trans level.le)
  have z : (B.address j).val=0 := by
    have := (B.address j).isLt
    simp only [e,pow_zero] at this
    omega
  simpa [e,z] using hc j

/-- For n<2dt, ordinary sampling from a finite grid gives the same error.
The whole cube provides the exact level-zero net. -/
theorem small_level_sampling {q d n t m : ℕ} (hq : 2≤q) (hd : 0<d) (ht : 0<t)
    (hK : 4≤d*t) (dim : d≤q^t) (low : n<2*(d*t))
    {ε : ℝ} (ep : 0<ε) (small : ε≤1/2) (mp : 0<m)
    (large : 33*((d*t:ℕ):ℝ)*Real.log q≤m*ε^2) :
    ∃ P : Finset (Point d), IsAlmostNet q n m ε P ∧ IsAlmostNet q 0 (q^n*m:ℕ) 0 P := by
  have qp : 0<q := by omega
  letI : Nonempty (Grid q d n) := ⟨fun _ ↦ ⟨0,pow_pos qp _⟩⟩
  let A (j : BoxesAt q d n) := gridEvent (n:=n) j.box
  have mean (j : BoxesAt q d n) : ((q^n*m:ℕ):ℝ)*(A j).card/Fintype.card (Grid q d n)=m := by
    have size := grid_event_count hq j.box j.1.property
    apply (div_eq_iff (by exact_mod_cast (Fintype.card_pos (α:=Grid q d n)).ne')).mpr
    exact_mod_cast (show (q^n*m)*(A j).card=m*Fintype.card (Grid q d n) by
      rw [←size]; dsimp only [A]; ring)
  have total : (q^n*m)*Fintype.card Unit=q^n*m := by simp
  have coarse : q^n*m=q^0*((q^n*m)*1) := by simp
  have gen := net_from_blocks (q:=q) (n:=n) (k:=0) (m:=m) (T:=q^n*m) (e:=1) (U:=Unit)
    hd hq (Nat.zero_le _) hK ep small mp large (small_test_count hq ht dim low) A mean
    (fun z _ ↦ gridPoint z) (fun z _ ↦ gridPoint_cube hq z) (by
      intro B hn
      refine ⟨indexOfBox B hn,fun z ↦ ?_⟩
      by_cases inB : gridPoint z∈B.carrier <;> simp [markedCount,A,gridEvent,indexOfBox,BoxesAt.box,inB])
    (by
      intro B hb z
      simp [markedCount,root_box_mem B hb _ (gridPoint_cube hq z)])
    total coarse
  simpa only [mul_one] using gen

end
end AlmostNets
