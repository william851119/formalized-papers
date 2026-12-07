import ConvexHoles.TowerMass
import ConvexHoles.TowerPath
import ConvexHoles.TowerZeroBranches

namespace ConvexHoles.Tower
open Finset WithZero
open scoped Classical WithZero CharTwo
noncomputable section

/-- Local input on a family of normalized places of the concrete binary
tower. The level-based valuations and both children above zero are
specified pointwise; no count of the exceptional places is an input. -/
structure PlaceModel {P : ℕ → Type*} (T : QuadraticPlaceTree P) where
  v : ∀ n,P n → Valuation (level n).carrier ℤᵐ⁰
  positive : ∀ n q, 0<T.ramification n q ∧ T.ramification n q≤2 ∧ 0<T.inertia n q
  restrict : ∀ n q a,v (n+1) q ((level n).nextBase a)=(v n (T.parent n q) a)^(T.ramification n q)
  integralIndex : ∀ n q c, v n (T.parent n q) ((level n).x^3-(c^2+c))≤1 → T.ramification n q=1
  zeroPlace : ∀ n,P n
  escape : ∀ n,P (n+1)
  infinity : ∀ n,P n
  baseZero : ∀ p,v 0 p (level 0).x<1 ↔ p=zeroPlace 0
  baseInfinity : ∀ p,1<v 0 p (level 0).x ↔ p=infinity 0
  normalizedZero : v 0 (zeroPlace 0) (level 0).x=exp (-1:ℤ)
  infinityVal : ∀ n,v n (infinity n)=(level n).infinity
  zeroDegree : T.degree 0 (zeroPlace 0)=1
  zeroParent : ∀ n,T.parent n (zeroPlace (n+1))=zeroPlace n
  escapeParent : ∀ n,T.parent n (escape n)=zeroPlace n
  zeroRoot : ∀ n,v (n+1) (zeroPlace (n+1)) (level n).nextRoot<1
  escapeRoot : ∀ n,v (n+1) (escape n) ((level n).nextRoot+(1 : (level n).next.carrier))<1
  infinityParent : ∀ n,T.parent n (infinity (n+1))=infinity n

namespace PlaceModel
variable {P : ℕ → Type*} {T : QuadraticPlaceTree P} (M : PlaceModel T)

def ZeroPath (n : ℕ) (p : P n) : Prop :=
  M.v n p ((pathAt n).val.x 0)<1 ∧ ∀ i,i<n → M.v n p ((pathAt n).val.z i)<1

def Escaped (n j : ℕ) (p : P n) : Prop :=
  j<n ∧ M.v n p ((pathAt n).val.x 0)<1 ∧ (∀ i,i<j → M.v n p ((pathAt n).val.z i)<1) ∧
    M.v n p ((pathAt n).val.z j+1)<1

theorem small_lift {n} (q : P (n+1)) (a : (level n).carrier) :
    M.v (n+1) q ((level n).nextBase a)<1 ↔ M.v n (T.parent n q) a<1 := by
  rw [M.restrict,pow_lt_one_iff_of_nonneg zero_le' (M.positive n q).1.ne']

theorem large_lift {n} (q : P (n+1)) (a : (level n).carrier) :
    1<M.v (n+1) q ((level n).nextBase a) ↔ 1<M.v n (T.parent n q) a := by
  rw [M.restrict,one_lt_pow_iff_of_nonneg zero_le' (M.positive n q).1.ne']

private theorem plus_one_unit {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x : K} (h : v x<1) : v (x+1)=1 := by
  simpa using v.map_add_eq_of_lt_right (show v x<v 1 by simpa using h)

theorem zero_children (n : ℕ) :
    T.fiber n (M.zeroPlace n)={M.zeroPlace (n+1),M.escape n} ∧
    ∀q∈T.fiber n (M.zeroPlace n),T.ramification n q=1 ∧ T.inertia n q=1 := by
  apply T.two_children_exhaust n _ ((T.mem_fiber ..).mpr (M.zeroParent n))
    ((T.mem_fiber ..).mpr (M.escapeParent n)) _ (fun q _ => ⟨(M.positive n q).1,(M.positive n q).2.2⟩)
  intro eq
  have sm := M.zeroRoot n
  rw [eq] at sm
  exact (M.escapeRoot n).ne (plus_one_unit _ sm)

theorem zero_path_iff (n : ℕ) (p : P n) : M.ZeroPath n p ↔ p=M.zeroPlace n := by
  induction n with
  | zero => simpa [ZeroPath,(pathAt 0).property] using M.baseZero p
  | succ n ih =>
    have stage : M.ZeroPath (n+1) p ↔ M.ZeroPath n (T.parent n p) ∧ M.v (n+1) p (level n).nextRoot<1 := by
      dsimp only [ZeroPath]
      rw [pathAt_next_old (Nat.zero_le n),M.small_lift]
      constructor
      · rintro ⟨zero,roots⟩
        exact ⟨⟨zero,fun i hi => (M.small_lift ..).mp (pathAt_root_old hi ▸ roots i (by omega))⟩,
          pathAt_next_root n ▸ roots n (by omega)⟩
      · rintro ⟨⟨zero,roots⟩,last⟩
        refine ⟨zero,fun i hi => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with old|rfl
        · rw [pathAt_root_old old,M.small_lift]
          exact roots i old
        · rwa [pathAt_next_root]
    rw [stage,ih]
    constructor
    · rintro ⟨parent,small⟩
      have mem := (T.mem_fiber ..).mpr parent
      rw [(M.zero_children n).1] at mem
      rcases (show p=M.zeroPlace (n+1) ∨ p=M.escape n by simpa using mem) with ans|rfl
      · exact ans
      · exfalso
        exact (M.escapeRoot n).ne (plus_one_unit _ small)
    · rintro rfl
      exact ⟨M.zeroParent n,M.zeroRoot n⟩

theorem zero_base_order (n : ℕ) :
    M.v n (M.zeroPlace n) ((pathAt n).val.x 0)=exp (-1:ℤ) := by
  induction n with
  | zero => simpa [(pathAt 0).property] using M.normalizedZero
  | succ n ih =>
    rw [pathAt_next_old (Nat.zero_le n),M.restrict,M.zeroParent,ih,
      ((M.zero_children n).2 _ ((T.mem_fiber ..).mpr (M.zeroParent n))).1,pow_one]

theorem zero_degrees (n : ℕ) : T.degree n (M.zeroPlace n)=1 ∧ T.degree (n+1) (M.escape n)=1 := by
  have zero (k : ℕ) : T.degree k (M.zeroPlace k)=1 := by
    induction k with
    | zero => exact M.zeroDegree
    | succ k ih =>
      have mem := (T.mem_fiber ..).mpr (M.zeroParent k)
      rw [T.degree_above _ _ _ mem,ih,((M.zero_children k).2 _ mem).2,Nat.one_mul]
  have mem := (T.mem_fiber ..).mpr (M.escapeParent n)
  exact ⟨zero n,by rw [T.degree_above _ _ _ mem,zero,((M.zero_children n).2 _ mem).2,Nat.one_mul]⟩

theorem escaped_fresh (n : ℕ) (p : P (n+1)) : M.Escaped (n+1) n p ↔ p=M.escape n := by
  have stage : M.Escaped (n+1) n p ↔ M.ZeroPath n (T.parent n p) ∧ M.v (n+1) p ((level n).nextRoot+(1 : (level n).next.carrier))<1 := by
    simp only [Escaped,ZeroPath,Nat.lt_succ_self,true_and,pathAt_next_old (Nat.zero_le n),M.small_lift,pathAt_next_root]
    constructor
    · rintro ⟨z,prior,root⟩
      exact ⟨⟨z,fun i hi => (M.small_lift ..).mp (pathAt_root_old hi ▸ prior i hi)⟩,root⟩
    · rintro ⟨⟨z,prior⟩,root⟩
      exact ⟨z,fun i hi => by rw [pathAt_root_old hi,M.small_lift]; exact prior i hi,root⟩
  rw [stage,M.zero_path_iff]
  constructor
  · rintro ⟨parent,small⟩
    have mem := (T.mem_fiber ..).mpr parent
    rw [(M.zero_children n).1] at mem
    rcases (show p=M.zeroPlace (n+1) ∨ p=M.escape n by simpa using mem) with rfl|ans
    · exfalso
      exact small.ne (plus_one_unit _ (M.zeroRoot n))
    · exact ans
  · rintro rfl
    exact ⟨M.escapeParent n,M.escapeRoot n⟩

theorem escaped_old {n j : ℕ} (valid : j<n) (p : P (n+1)) :
    M.Escaped (n+1) j p ↔ M.Escaped n j (T.parent n p) := by
  simp only [Escaped,valid,valid.trans (Nat.lt_succ_self n),true_and,pathAt_next_old (Nat.zero_le n),
    pathAt_root_old valid,M.small_lift]
  have root : (pathAt (n+1)).val.z j+1=(level n).nextBase ((pathAt n).val.z j+1) := by
    rw [pathAt_root_old valid,map_add,map_one]
    rfl
  rw [pathAt_root_old valid] at root
  rw [root,M.small_lift]
  constructor <;> rintro ⟨z,prior,root⟩ <;> refine ⟨z,fun i hi => ?_,root⟩
  · exact (M.small_lift ..).mp (pathAt_root_old (hi.trans valid) ▸ prior i hi)
  · rw [pathAt_root_old (hi.trans valid),M.small_lift]
    exact prior i hi

/-- Finite, actual fibers of the first nonzero residue along the zero path. -/
def stratum : (n : ℕ) → ℕ → Finset (P n)
  | 0,_ => ∅
  | n+1,j => if j=n then {M.escape n} else T.aboveSet n (stratum n j)

theorem stratum_iff (n j : ℕ) (p : P n) : p∈M.stratum n j ↔ M.Escaped n j p := by
  induction n with
  | zero => simp [stratum,Escaped]
  | succ n ih =>
    by_cases eq : j=n
    · subst j
      simp [stratum,M.escaped_fresh]
    · simp only [stratum,if_neg eq,QuadraticPlaceTree.aboveSet,mem_biUnion]
      have above : (∃a∈M.stratum n j,p∈T.fiber n a) ↔ T.parent n p∈M.stratum n j := by
        simp only [T.mem_fiber]
        constructor
        · rintro ⟨a,ha,rfl⟩
          exact ha
        · exact fun h => ⟨_,h,rfl⟩
      rw [above,ih]
      by_cases prior : j<n
      · exact (M.escaped_old prior p).symm
      · simp [Escaped,prior,show ¬j<n+1 by omega]

end PlaceModel
end
end ConvexHoles.Tower
