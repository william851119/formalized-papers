import BrownErdosSos.IntervalArithmetic

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section

def FitsInterval (m : ℕ→ℕ) (z g : ℕ) : Prop :=
  ∃ a b,a<b ∧ b≤z ∧ segment m a b+(b-a)≤g ∧ g≤2*segment m a b

def Alternatives (m : ℕ→ℕ) (z g : ℕ) : Prop :=
  (∃i<z,g≤2*m i) ∨ FitsInterval m z g ∨ g≤2*m 0+2*m (z-1)-1 ∨
    ∃a b,1≤a ∧ a≤b ∧ b<z ∧ g+1=2*segment m 0 a+2*segment m b z

/-- The interval selection used for even target sizes in Claim 2.11. -/
theorem even_interval {m : ℕ→ℕ} {z g : ℕ} (low : ∀i,i<z → 0<m i) (pos : 0<g)
    (even : Even g) (hi : g≤2*segment m 0 z) : (∃i<z,g≤2*m i) ∨ FitsInterval m z g := by
  by_cases one : ∃i<z,g≤2*m i
  · exact Or.inl one
  push Not at one
  obtain ⟨h,rfl⟩ := even
  obtain ⟨a,b,_,bz,J⟩ := minimal_interval (m:=m) (show 0<h by omega) (Nat.zero_le z) (by omega)
  obtain ⟨_,cap,_⟩ := minimal_shape low (fun i hi=>by have := one i hi; omega) bz J
  exact Or.inr ⟨a,b,J.nonempty,bz,by omega,by have := J.reaches; omega⟩

/-- Claim 2.13. The four numerical alternatives in the paper apply to
every positive size at most the sum of the capacities minus one. -/
theorem claim2_13 {m : ℕ→ℕ} {z g : ℕ} (low : ∀i,i<z → 0<m i) (pos : 0<g)
    (hi : g≤2*segment m 0 z-1) : Alternatives m z g := by
  by_cases whole : ∃i<z,g≤2*m i
  · exact Or.inl whole
  push Not at whole
  by_cases fit : FitsInterval m z g
  · exact Or.inr (Or.inl fit)
  by_cases ends : g≤2*m 0+2*m (z-1)-1
  · exact Or.inr (Or.inr (Or.inl ends))
  apply Or.inr ∘ Or.inr ∘ Or.inr
  let h := (g+1)/2
  have hp : 0<h := by dsimp [h]; omega
  have gz : g≤2*h ∧ 2*h≤g+1 := by dsimp [h]; omega
  have small (i) (iz : i<z) : m i<h := by have := whole i iz; omega
  have shape (a b : ℕ) (bz : b≤z) (min : Minimal m h a b) :
      a+1<b ∧ segment m (a+1) b=h-1 ∧ (∀i,a<i → i+1<b → m i=1) ∧ g+1=2*h := by
    obtain ⟨ab,cap,sharp⟩ := minimal_shape low small bz min
    have high := min.reaches
    have lower : g<segment m a b+(b-a) := by
      by_contra! few
      exact fit ⟨a,b,min.nonempty,bz,few,by omega⟩
    obtain ⟨eq,ones⟩ := sharp (by omega)
    exact ⟨ab,eq,ones,by omega⟩
  let endsOf := (range (z+1)).filter (fun b=>∃a,Minimal m h a b)
  obtain ⟨a,b,_,bz,min⟩ := minimal_interval hp (Nat.zero_le z) (show h≤segment m 0 z by omega)
  have populated : endsOf.Nonempty := ⟨b,mem_filter.mpr ⟨mem_range.mpr (by omega),a,min⟩⟩
  obtain ⟨v,ok,maximal⟩ := endsOf.exists_max_image id populated
  obtain ⟨vz0,u,J⟩ := mem_filter.mp ok
  have vz : v≤z := Nat.le_of_lt_succ (mem_range.mp vz0)
  obtain ⟨uv,short,ones,gOdd⟩ := shape u v vz J
  have terminal : v=z := by
    by_contra ne
    have mpos := low v (by omega)
    have plus := segment_succ m (a:=u+1) (b:=v) (by omega)
    obtain ⟨i,j,ui,jv,JJ⟩ := minimal_interval hp (show u+1≤v+1 by omega)
      (show h≤segment m (u+1) (v+1) by omega)
    have endsAt : j=v+1 := by
      by_contra neq
      have le := segment_mono m ui (show j≤v by omega)
      have enough := JJ.reaches
      omega
    have member : j∈endsOf := mem_filter.mpr ⟨mem_range.mpr (by omega),i,JJ⟩
    have upper : j≤v := maximal j member
    omega
  subst v
  let last := z-1
  have tail : last+1=z := by dsimp [last]; omega
  have uz : u+1≤last := by dsimp [last]; omega
  have allOne (w : ℕ) (uw : u+1≤w) (wl : w≤last) : segment m w last=last-w := by
    have eq : segment m w last=∑_i∈Ico w last,(1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨left,right⟩ := mem_Ico.mp hi
      exact ones i (by omega) (by omega)
    simpa only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Nat.card_Ico] using eq
  have bulk := segment_succ m uz
  rw [tail,short,allOne _ le_rfl uz] at bulk
  have firstPos := low 0 (by omega)
  change ¬g≤2*m 0+2*m last-1 at ends
  let y := last-(h-m 0-m last)
  have uy : u+1≤y := by dsimp [y]; omega
  have yl : y≤last := Nat.sub_le ..
  have suffix := segment_succ m yl
  rw [tail,allOne y uy yl] at suffix
  refine ⟨1,y,le_rfl,by omega,by omega,?_⟩
  rw [show segment m 0 1=m 0 from segment_unit m 0]
  dsimp [y] at suffix
  dsimp [y]
  omega

end
end BrownErdosSos.EvenUpper
