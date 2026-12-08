import TightJoints.Varieties.Transverse
import TightJoints.Varieties.Replacement
import TightJoints.Varieties.Incidences
import TightJoints.Varieties.Selection
import KKEntropy.FlatCountsDetection

namespace TightJoints.Varieties.Incidences
open Curves Module MvPolynomial Finset
open KKEntropy.Questions.FlatCounts.Jets (Space dimension degree earliest before before_self)
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ}
variable {V : L→Variety K d} (C : Incidences V P)

private def enum (e : Finset L) := (Fintype.equivFin ↥e).symm
private abbrev localIndex (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (l : L) (h : p∈C.sites l) :=
  (C.localSites l).Index (fun q => tag q.val) (fun q => a q.val) n ⟨p,h⟩
private def op (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (l : L) (h : p∈C.sites l)
    (j : C.localIndex tag a n p l h) :=
  (C.localSites l).selected (fun q => tag q.val) (fun q => a q.val) n ⟨p,h⟩ j

omit [Fintype P] in
private theorem detect (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (e : Finset L)
    (incident : ∀l∈e,p∈C.sites l) (joint : IsJoint V (C.point p) e)
    (f : Ambient d K) (bound : f.totalDegree≤n) (t : ℕ)
    (prior : ∀ q,Kakeya.Vanishes (before tag a p t q) (C.point q) f)
    (live : ¬Kakeya.Vanishes (t+1) (C.point p) f) :
    let l (i : Fin (Fintype.card ↥e)) := (enum e i).val
    let h (i) := incident (l i) (enum e i).prop
    ∃ j : ∀i,C.localIndex tag a n p (l i) (h i),
      eval (C.point p) ((List.ofFn (fun i => C.op tag a n p (l i) (h i) (j i))).prod f)≠0 := by
  classical
  dsimp only
  let g := enum e
  let l (i : Fin (Fintype.card ↥e)) := (g i).val
  let h (i) := incident (l i) (g i).prop
  let W (i) := V (l i)
  let J (i) := C.localIndex tag a n p (l i) (h i)
  let S (i) (j : J i) := C.op tag a n p (l i) (h i) j
  let level (i) (j : J i) := j.1.val
  have localOrd (i) (j : J i) : S i j∈operators d K (level i j) :=
    (C.localSites _).selected_order _ _ _ _ j
  obtain ⟨b,basis_mem⟩ := joint
  choose hp sm tan using basis_mem
  let u := Equiv.sigmaCongrLeft (β:=fun z : ↥e => Fin (V z.val).dim) g
  let basis := b.reindex u.symm
  have tangent (i j) : basis ⟨i,j⟩∈(W i).tangent (C.point p) := by
    simpa only [basis,Basis.reindex_apply,Equiv.symm_symm,u,Equiv.sigmaCongrLeft_apply] using tan (g i) j
  have van : Kakeya.Vanishes t (C.point p) f := by simpa only [before_self] using prior p
  unfold Kakeya.Vanishes at live
  push Not at live
  obtain ⟨α,lt,nz⟩ := live
  have deg : α.degree=t := by
    have hlt : ¬α.degree<t := fun q => nz (van α q)
    omega
  rw [←deg] at van
  obtain ⟨r,O,total,ord,vanishes,found⟩ := transverse_detect W (C.point p)
    (fun i => hp (g i)) (fun i => sm (g i)) basis tangent α f van nz
  apply select_all J S level localOrd (C.point p) f O r ord found
  intro i R hr nonzero
  let m := (∑j,r j)-r i
  have ri : r i ≤ ∑j,r j := single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have full : r i+m=t := by dsimp [m]; omega
  let q : C.sites (l i) := ⟨p,h i⟩
  have earlier (z : C.sites (l i)) : Kakeya.Vanishes
      (before (fun y : C.sites (l i) => tag y.val) (fun y => a y.val) q (r i+m) z)
      ((C.localSites (l i)).point z) f := by rw [full]; exact prior z.val
  exact (C.localSites (l i)).replace (fun y => tag y.val) (fun y => a y.val) q f bound earlier hr
    (vanishes i) nonzero

/-- The polynomial dimension inequality for an arbitrary choice of one
transverse edge at every joint ([21], Lemma 5.9). Conditions are assigned
on all marked incidences before the edges are chosen. -/
theorem spanning [Nonempty P] (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (edge : P→Finset L)
    (joint : ∀ p,IsJoint V (C.point p) (edge p))
    (inc : ∀p,∀l∈edge p,p∈C.sites l) :
    (n+d).choose d ≤ ∑p,∏l∈edge p,C.count tag a n p l := by
  classical
  let l (p : P) (i : Fin (Fintype.card ↥(edge p))) := (enum (edge p) i).val
  let h (p i) := inc p (l p i) (enum (edge p) i).prop
  let J (p i) := C.localIndex tag a n p (l p i) (h p i)
  let T := (p : P) × ((i : Fin (Fintype.card ↥(edge p)))→J p i)
  let test (z : T) : Space K d n →ₗ[K] K :=
    ((aeval (C.point z.1)).toLinearMap.comp (List.ofFn
      (fun i => C.op tag a n z.1 (l z.1 i) (h z.1 i) (z.2 i))).prod).comp (restrictSupport K _).subtype
  let ev := LinearMap.pi test
  have inj : Function.Injective ev := (injective_iff_map_eq_zero _).mpr fun f zero => by
    by_contra nz
    obtain ⟨p,t,_,live,early⟩ := earliest C.point tag a f.val (degree f) (fun h => nz (Subtype.ext h))
    obtain ⟨j,pos⟩ := C.detect tag a n p (edge p) (inc p) (joint p) f.val (degree f) t early live
    exact pos (congrFun zero (⟨p,j⟩:T))
  calc
    _ = finrank K (Space K d n) := dimension.symm
    _ ≤ finrank K (T→K) := LinearMap.finrank_le_finrank_of_injective inj
    _ = ∑p,∏i,Fintype.card (J p i) := by simp [T,finrank_fintype_fun_eq_card,Fintype.card_pi]
    _ = _ := by
      apply sum_congr rfl
      intro p _
      rw [←(edge p).prod_coe_sort (fun l => C.count tag a n p l),←(enum (edge p)).prod_comp]
      apply prod_congr rfl
      intro i _
      rw [C.count_at tag a n p _ (h p i)]
      exact (C.localSites _).card_index ..

end
end TightJoints.Varieties.Incidences
