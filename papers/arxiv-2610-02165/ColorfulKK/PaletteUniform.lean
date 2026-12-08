import ColorfulKK.Palettes
import ColorfulKK.Independence

namespace ColorfulKK.Triangle
open CliquePowers.Entropy EntropyTuran.Mixture Real Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem onePalette_close (hr : 3≤r) (sym : G.Symmetric P) :
    tv (push (extension G P 1) (fun z=>(z.1,freshOne G z))) (joint P (paletteLaw G hr))≤
      sqrt ((4*((r:ℝ)-2)*((r:ℝ)-1)*slack G P)/2) := by
  let R := push (extension G P 1) (fun z=>(z.1,freshOne G z))
  have orig : push R Prod.fst=P := by dsimp [R]; rw [push_comp]; exact extension_old G P 1
  apply corollary6_11 R P (onePalette G) (fun a=>card_pos.mp (by rw [onePalette_size]; omega)) orig
    (n:=r-2)
  · rintro ⟨a,c⟩ pos
    obtain ⟨⟨b,v⟩,h,valid⟩ := (push_mass_pos_iff ..).mp pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact onePalette_member G (extension_candidate G P _ _ _ valid)
  · exact fun a _=>onePalette_size G a
  · have low := (lemma6_5de G P hr sym).1
    change _≤nats R-nats (push (extension G P 1) Prod.fst) at low
    rw [extension_old] at low
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat]; linarith

theorem twoPalette_close (hr : 3≤r) (sym : G.Symmetric P) :
    tv (push (extension G P 2) (fun z=>(z.1,freshTwo G z))) (joint P (palettePairLaw G hr))≤
      sqrt ((4*((r:ℝ)-2)*((r:ℝ)-1)*slack G P)/2) := by
  let R := push (extension G P 2) (fun z=>(z.1,freshTwo G z))
  have orig : push R Prod.fst=P := by dsimp [R]; rw [push_comp]; exact extension_old G P 2
  apply corollary6_11 R P (twoPalette G)
    (fun a=>card_pos.mp (by rw [twoPalette_size]; exact Nat.mul_pos (by omega) (by omega))) orig (n:=(r-1)*(r-2))
  · rintro ⟨a,c⟩ pos
    obtain ⟨⟨b,v⟩,h,valid⟩ := (push_mass_pos_iff ..).mp pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact twoPalette_member G (extension_candidate G P _ _ _ valid)
  · exact fun a _=>twoPalette_size G a
  · have low := (lemma6_5de G P hr sym).2
    change _≤nats R-nats (push (extension G P 2) Prod.fst) at low
    rw [extension_old] at low
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤r),Nat.cast_sub (by omega : 2≤r),Nat.cast_one,Nat.cast_ofNat,mul_comm ((r:ℝ)-1)]
    linarith

structure ExactProperties (hr : 3≤r) : Prop where
  first : (fullWeights G P).mass 0=1/((r:ℝ)-1)^2
  second : (fullWeights G P).mass 1=((r:ℝ)-2)/((r:ℝ)-1)^2
  third : (fullWeights G P).mass 2=((r:ℝ)-2)/((r:ℝ)-1)
  independent : fullMix G P=freshIndependent G P
  conditional : tailMix G P=freshAtVertex G P
  colors : push (extension G P 1) (fun z=>(z.1,freshOne G z))=joint P (paletteLaw G hr)
  pairs : push (extension G P 2) (fun z=>(z.1,freshTwo G z))=joint P (palettePairLaw G hr)

/-- The five equality conclusions on pp. 20–21 hold for every symmetric
triangle law with zero entropy deficit. -/
theorem lemma6_1 (hr : 3≤r) (sym : G.Symmetric P) (exact' : slack G P=0) : ExactProperties G P hr := by
  have weights := lemma6_5c G P hr sym (by rw [exact']; norm_num)
  simp only [exact',mul_zero,abs_nonpos_iff,sub_eq_zero] at weights
  have a := full_close G P hr sym
  have b := tail_close G P hr sym
  have c := onePalette_close G P hr sym
  have d := twoPalette_close G P hr sym
  simp only [exact',mul_zero,zero_div,sqrt_zero] at a b c d
  exact ⟨weights.1,weights.2.1,weights.2.2,(tv_zero_iff ..).mp (le_antisymm a (tv_nonneg ..)),
    (tv_zero_iff ..).mp (le_antisymm b (tv_nonneg ..)),(tv_zero_iff ..).mp (le_antisymm c (tv_nonneg ..)),
    (tv_zero_iff ..).mp (le_antisymm d (tv_nonneg ..))⟩

end
end ColorfulKK.Triangle
