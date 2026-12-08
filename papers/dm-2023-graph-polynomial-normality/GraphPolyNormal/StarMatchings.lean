import GraphPolyNormal.MatchingDelete
import GraphPolyNormal.CoefficientAtom
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace GraphPolyNormal.Examples
open SimpleGraph Finset Polynomial Match Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

abbrev StarVertices (n : ℕ) := Fin n × Option (Fin n)

def stars (n : ℕ) : SimpleGraph (StarVertices n) where
  Adj x y := x.1=y.1 ∧ ((x.2=none ∧ y.2≠none) ∨ (x.2≠none ∧ y.2=none))
  symm := ⟨fun _ _ ⟨eq,h⟩=>⟨eq.symm,h.elim (fun p=>Or.inr p.symm) (fun p=>Or.inl p.symm)⟩⟩
  loopless := ⟨by simp⟩

private def rows {n : ℕ} (S : Finset (StarVertices n)) : Finset (Fin n) :=
  univ.filter (fun i=>(i,none)∈S)
private def full {n : ℕ} (S : Finset (StarVertices n)) : Prop :=
  ∀i,(i,none)∈S → ∀j,(i,some j)∈S

private def leafMap {n : ℕ} (i : Fin n) : Fin n ↪ StarVertices n :=
  ⟨fun j=>(i,some j),fun _ _ h=>Option.some.inj (congrArg Prod.snd h)⟩

private theorem adjacentLeaves {n : ℕ} {S : Finset (StarVertices n)} (h : full S)
    {i : Fin n} (hi : (i,none)∈S) :
    nbrs (stars n) S (i,none)=univ.map (leafMap i) := by
  ext ⟨k,j⟩
  cases j with
  | none=>simp [nbrs,stars,leafMap]
  | some j=>
    by_cases eq : i=k
    · subst k
      simp [nbrs,stars,leafMap,h i hi j]
    · simp [nbrs,stars,leafMap,eq]

private theorem star_on {n : ℕ} (S : Finset (StarVertices n)) (h : full S) :
    on (stars n) S=(1+(n:ℝ[X])*X)^(rows S).card := by
  generalize qeq : (rows S).card=q
  induction q generalizing S with
  | zero=>
    have empty : edgesOn (stars n) S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨e,he⟩ mem
      have sub := (mem_filter.mp mem).2
      have none (i : Fin n) : (i,none)∉S := by
        have no := card_eq_zero.mp qeq
        intro m
        exact notMem_empty i (no ▸ (show i∈rows S by simpa [rows] using m))
      induction e using Sym2.inductionOn with
      | _ x y=>
        change (stars n).Adj x y at he
        have a := sub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
        have b := sub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
        rcases he.2 with ⟨hx,_⟩|⟨_,hy⟩
        · exact none x.1 (by simpa [←hx] using a)
        · exact none y.1 (by simpa [←hy] using b)
    have single : independentSets (stars n).lineGraph ∅={∅} := by
      ext M
      simp only [mem_independentSets,subset_empty,mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl,by simp [IsIndepSet]⟩
    simp [on,empty,indepOn,single]
  | succ q ih=>
    have pos : 0<(rows S).card := by omega
    obtain ⟨i,im⟩ := card_pos.mp pos
    have hi : (i,none)∈S := (mem_filter.mp im).2
    let T := S.erase (i,none)
    have rt : rows T=(rows S).erase i := by ext k; simp [T,rows]
    have ct : (rows T).card=q := by rw [rt,card_erase_of_mem im,qeq]; omega
    have ft : full T := by
      intro k mk j
      exact mem_erase.mpr ⟨by simp,(h k (mem_erase.mp mk).2 j)⟩
    have adj := adjacentLeaves h hi
    have per (w : ↥(nbrs (stars n) S (i,none))) : on (stars n) (T.erase w.val)=(1+(n:ℝ[X])*X)^q := by
      obtain ⟨j,_,eq⟩ := Finset.mem_map.mp (show w.val∈univ.map (leafMap i) by rw [←adj]; exact w.prop)
      have ew : w.val=(i,some j) := eq.symm
      apply ih
      · intro k mk b
        have m := (mem_erase.mp mk).2
        have ki : k≠i := by
          intro eq
          exact (mem_erase.mp m).1 (by rw [eq])
        exact mem_erase.mpr ⟨by simp [ew,ki],ft k m b⟩
      · rwa [show rows (T.erase w.val)=rows T by ext k; simp [rows,ew]]
    rw [delete (stars n) hi]
    change on (stars n) T+X*∑w : nbrs (stars n) S (i,none),on (stars n) (T.erase w.val)=_
    simp only [per,ih T ft ct,sum_const,card_univ,Fintype.card_coe,adj,card_map,Fintype.card_fin,
      nsmul_eq_mul,pow_succ]
    ring

/-- The matching enumerator of n disjoint n-leaf stars. -/
theorem stars_polynomial (n : ℕ) : matchingPolynomial (stars n)=(1+(n:ℝ[X])*X)^n := by
  rw [←on_univ]
  simpa [rows] using star_on (univ:Finset (StarVertices n)) (by simp [full])

theorem stars_vertex_count (n : ℕ) : Fintype.card (StarVertices n)=n*(n+1) := by
  simp [StarVertices]

theorem stars_maxDegree (n : ℕ) : (stars n).maxDegree=n := by
  have atCenter (i : Fin n) : (stars n).degree (i,none)=n := by
    have e := adjacentLeaves (S:=(univ:Finset (StarVertices n))) (by simp [full]) (mem_univ (i,none))
    have eq : (stars n).neighborFinset (i,none)=univ.map (leafMap i) := by
      convert e using 1
      ext v
      simp [nbrs]
    simp [←card_neighborFinset_eq_degree,eq]
  have atLeaf (i j : Fin n) : (stars n).degree (i,some j)=1 := by
    have e : (stars n).neighborFinset (i,some j)={(i,none)} := by
      ext ⟨k,b⟩
      cases b <;> simp [stars,eq_comm]
    simp [←card_neighborFinset_eq_degree,e]
  cases n with
  | zero=>simp
  | succ n=>
    refine le_antisymm ((stars _).maxDegree_le_of_forall_degree_le _ ?_) ?_
    · rintro ⟨i,_|j⟩
      · rw [atCenter]
      · rw [atLeaf]; omega
    · exact (atCenter 0).symm.le.trans ((stars _).degree_le_maxDegree _)

theorem stars_degree_small : (fun n=>((stars n).maxDegree:ℝ)) =o[atTop]
    (fun n=>(Fintype.card (StarVertices n):ℝ)) := by
  apply isLittleO_iff_nat_mul_le.mpr
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [stars_maxDegree,stars_vertex_count,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [Real.norm_of_nonneg (by positivity),mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (show (k:ℝ)≤(n:ℝ)+1 by exact_mod_cast (show k≤n+1 by omega)) (Nat.cast_nonneg _)

theorem stars_atom (n : ℕ) : mass (matchingPolynomial (stars n)) n=(n:ℝ)^n/(1+n)^n := by
  rw [mass,stars_polynomial]
  have deg : (1+(n:ℝ[X])*X).natDegree≤1 := by compute_degree
  have top := coeff_pow_of_natDegree_le (m:=n) deg
  simpa [coeff_one] using congrArg (fun x : ℝ=>x/(1+n)^n) top

theorem stars_not_normal : ¬Normal (fun n=>matchingPolynomial (stars n)) := by
  intro normal
  have van := atom_vanishes normal (fun n k=>by
    unfold mass
    apply div_nonneg
    · rw [matchingPolynomial,independence_coeff]; positivity
    · rw [stars_polynomial]; simp; positivity) id
  obtain ⟨n,small,pos⟩ := ((van.eventually_lt_const (exp_pos (-1))).and (eventually_ge_atTop 1)).exists
  have np : 0<(n:ℝ) := by positivity
  have bound : (1+1/(n:ℝ))^n≤exp 1 := calc
    _ ≤ (exp (1/(n:ℝ)))^n := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1/(n:ℝ))]) n
    _ = exp 1 := by rw [←exp_nat_mul]; congr 1; field_simp
  change mass (matchingPolynomial (stars n)) n < _ at small
  rw [stars_atom,exp_neg,div_lt_iff₀ (by positivity),inv_mul_eq_div,lt_div_iff₀ (exp_pos _)] at small
  have h : (1+1/(n:ℝ))^n*((n:ℝ)^n)=(1+n)^n := by
    rw [←mul_pow]; congr 1; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right bound (pow_nonneg np.le n)]


/-- The unrestricted maximum-degree implication attributed on journal page 5. -/
def PrintedDegreeCriterion : Prop :=
  ∀ (V : ℕ→Type) [∀n,Fintype (V n)] [∀n,DecidableEq (V n)] (G : ∀n,SimpleGraph (V n)),
    Tendsto (fun n=>Fintype.card (V n)) atTop atTop →
    (fun n=>((G n).maxDegree:ℝ)) =o[atTop] (fun n=>(Fintype.card (V n):ℝ)) →
    Normal (fun n=>matchingPolynomial (G n))

theorem not_printedDegreeCriterion : ¬PrintedDegreeCriterion := by
  intro allGraphs
  apply stars_not_normal (allGraphs StarVertices stars ?_ stars_degree_small)
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [stars_vertex_count]
  exact hn.trans (Nat.le_mul_of_pos_right n (Nat.succ_pos n))

end
end GraphPolyNormal.Examples
