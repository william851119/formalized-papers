import AlmostNets.Perturb
import AlmostNets.SamplingBudget

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

def markedCount {q d : ℕ} {I : Type*} [Fintype I] (B : BasicBox q d) (x : I → Point d) :=
  (univ.filter (fun i ↦ x i ∈ B.carrier)).card

private theorem count_as_sum {q d : ℕ} {U : Type*} [Fintype U] (B : BasicBox q d) (f : U → Point d) :
    markedCount B f=∑ i : U, (if f i∈B.carrier then (1:ℕ) else 0) := by simp [markedCount]

private theorem count_blocks {q d : ℕ} {I J : Type*} [Fintype I] [Fintype J] (B : BasicBox q d)
    (x : I → J → Point d) : markedCount B (fun p : I × J ↦ x p.1 p.2) = ∑ i,markedCount B (x i) := by
  simp only [count_as_sum]
  exact Fintype.sum_prod_type _

private theorem perturb_counts {q d n : ℕ} (hq : 2≤q) (hd : 0<d) {I : Type*} [Fintype I]
    (x : I → Point d) (cube : ∀ i,HalfOpenCube (x i)) :
    ∃ P : Finset (Point d), (∀ p∈P, HalfOpenCube p) ∧ P.card=Fintype.card I ∧
      ∀ B : BasicBox q d,B.level≤n → B.count P=markedCount B x := by
  obtain ⟨y,yc,same⟩ := perturb (n:=n) hd hq x cube
  refine ⟨univ.map y,?_,by simp,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact yc _
  · intro B hn
    simp [BasicBox.count,markedCount,filter_map,Function.comp_def,same B hn]

/-- Selecting good independent blocks gives a genuine finite set. Uniform
counts at every coarser box are preserved when repeated points are separated. -/
theorem net_from_blocks {X J U : Type*} [Fintype X] [Nonempty X] [Fintype J] [Fintype U]
    {d q n k T K m e : ℕ} (hd : 0<d) (hq : 2≤q) (k_le : k≤n) (hK : 4≤K)
    {ε : ℝ} (ep : 0<ε) (small : ε≤1/2) (mp : 0<m) (large : 33*(K:ℝ)*Real.log q≤m*ε^2)
    (tests : Fintype.card J≤q^(8*K)) (A : J → Finset X)
    (mean : ∀ j, (T:ℝ)*(A j).card/(Fintype.card X:ℝ)=m)
    (points : X → U → Point d) (cube : ∀ h u,HalfOpenCube (points h u))
    (atFine : ∀ B : BasicBox q d,B.level=n → ∃ j, ∀ h,
      markedCount B (points h)=if h∈A j then 1 else 0)
    (atCoarse : ∀ B : BasicBox q d,B.level=k → ∀ h,markedCount B (points h)=e)
    (total : T*Fintype.card U=q^n*m) (exactTotal : q^n*m=q^k*(T*e)) :
    ∃ P : Finset (Point d), IsAlmostNet q n m ε P ∧ IsAlmostNet q k (T*e:ℕ) 0 P := by
  obtain ⟨z,general⟩ := exists_balanced_sample hq hK tests A ep small (Nat.cast_pos.mpr mp) large mean
  let x (i : Fin T × U) := points (z i.1) i.2
  obtain ⟨P,unit,card,counts⟩ := perturb_counts (n:=n) hq hd x (fun i ↦ cube _ _)
  have cardP : P.card=q^n*m := by simpa [Fintype.card_prod,total] using card
  have cu : ∀ p∈P, UnitCube p := fun p hp ↦ (unit p hp).closed
  have blockSum (B : BasicBox q d) : markedCount B x=∑ i, markedCount B (points (z i)) :=
    count_blocks B (fun i ↦ points (z i))
  refine ⟨P,⟨cu,by exact_mod_cast cardP,?_⟩,⟨cu,by exact_mod_cast cardP.trans exactTotal,?_⟩⟩
  · intro B level
    obtain ⟨j,atBox⟩ := atFine B level
    rw [counts B level.le,blockSum]
    simp_rw [atBox]
    simpa [hits] using general j
  · intro B level
    rw [counts B (level.le.trans k_le),blockSum]
    simp [atCoarse B level]

end
end AlmostNets
