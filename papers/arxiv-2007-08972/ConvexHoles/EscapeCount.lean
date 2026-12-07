import ConvexHoles.EscapeProfile

namespace ConvexHoles.Tower.PlaceModel
open Finset WithZero
open scoped Classical WithZero
noncomputable section
variable {P : ℕ → Type*} {T : QuadraticPlaceTree P} (M : PlaceModel T)

theorem stratum_mass (j t : ℕ) : T.mass (j+1+t) (M.stratum (j+1+t) j)=2^(min t j) := by
  induction t with
  | zero =>
    simp [stratum,QuadraticPlaceTree.mass,(M.zero_degrees j).2]
  | succ t ih =>
    let n := j+1+t
    have prior : j<n := by dsimp [n]; omega
    have value := T.mass_above n (M.stratum n j) (e:=if n<2*j+1 then 1 else 2)
      (fun p hp q hq => M.escaped_index ((M.stratum_iff n j p).mp hp) q ((T.mem_fiber ..).mp hq))
    have same : M.stratum (n+1) j=T.aboveSet n (M.stratum n j) := if_neg prior.ne
    rw [←same] at value
    change T.mass n (M.stratum n j)=_ at ih
    rw [ih] at value
    change T.mass (n+1) (M.stratum (n+1) j)=_
    by_cases early : n<2*j+1
    · have low : t<j := by dsimp [n] at early; omega
      rw [if_pos early,one_mul,min_eq_left low.le] at value
      rw [min_eq_left (by omega : t+1≤j),pow_succ,value,Nat.mul_comm]
    · have high : j≤t := by dsimp [n] at early; omega
      rw [if_neg early,min_eq_right high] at value
      rw [min_eq_right (by omega : j≤t+1)]
      omega

/-- All first-escape classes which have reached their first simple pole.
The distinguished infinity place is kept separate. -/
def finiteSimple (n : ℕ) : Finset (P n) :=
  (range ((n+1)/2)).biUnion (M.stratum n)

theorem stratum_disjoint {i j : ℕ} (ne : i≠j) (n : ℕ) :
    Disjoint (M.stratum n i) (M.stratum n j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have a := (M.stratum_iff n i p).mp hi
  have b := (M.stratum_iff n j p).mp hj
  have excl {k l : ℕ} (sm : k<l) (u : M.Escaped n k p) (v : M.Escaped n l p) : False := by
    have lo := v.2.2.1 k sm
    have unit := (M.v n p).map_add_eq_of_lt_right
      (show M.v n p ((pathAt n).val.z k)<M.v n p 1 by simpa using lo)
    exact u.2.2.2.ne (by simpa using unit)
  exact (lt_or_gt_of_ne ne).elim (fun h => excl h a b) (fun h => excl h b a)

theorem finiteSimple_mass (n : ℕ) : 1+T.mass n (M.finiteSimple n)=2^((n+1)/2) := by
  have dis : ((range ((n+1)/2):Finset ℕ) : Set ℕ).PairwiseDisjoint (M.stratum n) :=
    fun i _ j _ ne => M.stratum_disjoint ne n
  rw [QuadraticPlaceTree.mass,finiteSimple,sum_biUnion dis]
  have value (j : ℕ) (hj : j∈range ((n+1)/2)) : T.mass n (M.stratum n j)=2^j := by
    have low := mem_range.mp hj
    have eq : j+1+(n-(j+1))=n := by omega
    apply (congrArg (fun k => T.mass k (M.stratum k j)) eq.symm).trans
    rw [M.stratum_mass,min_eq_right (by omega : j≤n-(j+1))]
  change 1+(∑ j∈range ((n+1)/2),T.mass n (M.stratum n j))=_
  rw [sum_congr rfl value]
  generalize (n+1)/2=m
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,←Nat.add_assoc,ih,pow_succ]; omega

theorem infinity_not_finiteSimple (n : ℕ) : M.infinity n∉M.finiteSimple n := by
  intro mem
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp mem
  exact ((M.infinity_origin n (M.infinity n)).mpr rfl).not_gt ((M.stratum_iff ..).mp hj).2.1

/-- Numerical and valuation-theoretic inputs for the genus calculation
for K₁ through Kₙ, with n=0 denoting the rational base. -/
theorem simple_pole_partition (n : ℕ) :
    ∃ S : Finset (P n), M.infinity n∉S ∧ 1+(∑ p∈S,T.degree n p)=2^((n+1)/2) ∧
    (∀p,p=M.infinity n ∨ p∈S → M.v n p (level n).x=exp (1:ℤ)) ∧
    (∀p,p≠M.infinity n → p∉S → 1<M.v n p (level n).x →
      ∃c : (level n).carrier,M.v n p ((level n).x^3-(c^2+c))≤1) := by
  refine ⟨M.finiteSimple n,M.infinity_not_finiteSimple n,M.finiteSimple_mass n,?_,?_⟩
  · intro p hp
    rcases hp with rfl|mem
    · rw [M.infinityVal,(level n).simple]
    · obtain ⟨j,hj,mem⟩ := mem_biUnion.mp mem
      have lt := mem_range.mp hj
      exact (M.escape_profile n j p ((M.stratum_iff ..).mp mem)).2 (by omega)
  · intro p notInf outside pole
    obtain ⟨j,esc,_⟩ := (M.pole_classes p pole).resolve_left notInf
    apply M.escape_shift esc
    by_contra! late
    exact outside (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),(M.stratum_iff ..).mpr esc⟩)

end
end ConvexHoles.Tower.PlaceModel
