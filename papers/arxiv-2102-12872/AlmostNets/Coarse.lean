import AlmostNets.Digits

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

theorem coarse_bounds {d q n : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 0<q) (hd : 0<d)
    (B : BasicBox q d) (hb : B.level≤n) :
    (q:ℝ)^(n-B.level)*((1-ε)*m) ≤ B.count P ∧
      (B.count P:ℝ) ≤ (q:ℝ)^(n-B.level)*((1+ε)*m) := by
  classical
  suffices step : ∀ k (C : BasicBox q d), C.level+k=n →
      (q:ℝ)^k*((1-ε)*m) ≤ C.count P ∧ (C.count P:ℝ) ≤ (q:ℝ)^k*((1+ε)*m) by
    exact step _ B (by omega)
  intro k
  induction k with
  | zero => intro C e; simpa using net.boxes C (by omega)
  | succ k ih =>
    intro C e
    let I : Finset (Fin d) := {⟨0,hd⟩}
    have one : I.card=1 := by simp [I]
    have bound (a : I→Fin q) := ih (C.split I a) (by rw [C.split_level,one]; omega)
    rw [C.count_eq_sum I hq P net.unitCube,Nat.cast_sum]
    constructor
    · have h := Finset.sum_le_sum (s:=univ) (fun a _ ↦ (bound a).1)
      simpa [Fintype.card_pi,one,pow_succ,mul_left_comm,mul_assoc,mul_comm] using h
    · have h := Finset.sum_le_sum (s:=univ) (fun a _ ↦ (bound a).2)
      simpa [Fintype.card_pi,one,pow_succ,mul_left_comm,mul_assoc,mul_comm] using h

theorem exact_halfOpen {d q n : ℕ} {m : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m 0 P) (hq : 0<q) (hd : 0<d) : ∀ x∈P, HalfOpenCube x := by
  classical
  let C : BasicBox q d := ⟨fun _ ↦ 0,fun _ ↦ ⟨0,by simp⟩⟩
  have lev : C.level=0 := by simp [C,BasicBox.level]
  have low := (coarse_bounds net hq hd C (by rw [lev]; omega)).1
  rw [lev,Nat.sub_zero,sub_zero,one_mul,← net.size] at low
  have eq : P.filter (·∈C.carrier)=P := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by exact_mod_cast low)
  intro x hx
  have inside := (Finset.mem_filter.mp (eq.symm ▸ hx)).2
  simpa [C,BasicBox.carrier,HalfOpenCube] using inside

end
end AlmostNets
