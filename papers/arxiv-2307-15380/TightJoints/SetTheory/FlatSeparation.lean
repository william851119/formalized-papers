import TightJoints.SetTheory.Flats

namespace TightJoints.SetTheory.Projected
open Finset Polynomial
open scoped Classical Polynomial
noncomputable section
variable {V K : Type*} [Field K] [DecidableEq V] {e : V ↪ K} {r d : ℕ}

omit [DecidableEq V] in
private theorem factor_ne (N : Nodes e d) (E : Finset V) (i : Fin d) :
    (vertex e E).eval (N.node i)≠0 := by
  simp only [vertex,eval_prod,eval_sub,eval_X,eval_C,ne_eq,prod_eq_zero_iff,sub_eq_zero]
  exact fun ⟨x,_,eq⟩ => N.avoid i x eq

omit [DecidableEq V] in
theorem mem_flat_iff (N : Nodes e d) (E : Finset V) (y : Fin d→K) :
    y∈vertexFlat (r:=r) N E ↔ ∃ p : K[X], p.Monic ∧ p.natDegree=r-E.card ∧
      ∀i,y i=(vertex e E).eval (N.node i)*p.eval (N.node i) := by
  let s := r-E.card
  rw [vertexFlat,AffineSubspace.mem_mk']
  constructor
  · rintro ⟨q,hq⟩
    let p := (monicEquivDegreeLT s).symm q
    refine ⟨p.val,p.property.1,p.property.2,?_⟩
    intro i
    have hv := congrFun hq i
    change (vertex e E).eval (N.node i)*q.val.eval (N.node i)=
      y i-(vertex e E).eval (N.node i)*N.node i^s at hv
    change _=_*(X^s+q.val).eval _
    rw [eval_add,eval_pow,eval_X,mul_add]
    linear_combination -hv
  · rintro ⟨p,mon,size,val⟩
    let P : {q : K[X] // q.Monic ∧ q.natDegree=s} := ⟨p,mon,size⟩
    let q := monicEquivDegreeLT s P
    have eq : X^s+q.val=p := congrArg Subtype.val ((monicEquivDegreeLT s).symm_apply_apply P)
    refine ⟨q,?_⟩
    funext i
    change (vertex e E).eval (N.node i)*q.val.eval (N.node i)=
      y i-(vertex e E).eval (N.node i)*N.node i^s
    rw [val,←eq,eval_add,eval_pow,eval_X]
    ring

omit [DecidableEq V] in
/-- Equal k-flats are separated by a section vanishing at k prescribed
evaluation nodes. At one more node, equality recovers the vertex label. -/
theorem flat_injective (N : Nodes e d) {E F : Finset V} (equal : E.card=F.card)
    (small : r-E.card<d) (same : vertexFlat (r:=r) N E=vertexFlat (r:=r) N F) : E=F := by
  classical
  let k := r-E.card
  let j : Fin d := ⟨k,small⟩
  let u : Fin k ↪ K := (Fin.castLEEmb small.le).trans N.node
  let p := vertex u univ
  let y (i : Fin d) := (vertex e E).eval (N.node i)*p.eval (N.node i)
  have inside : y∈vertexFlat (r:=r) N E := (mem_flat_iff N E y).mpr
    ⟨p,monic_vertex ..,by simp [p,k],fun _ => rfl⟩
  obtain ⟨q,mon,sz,coord⟩ := (mem_flat_iff N F y).mp (same ▸ inside)
  have root (i : Fin k) : q.eval (u i)=0 := by
    have h := coord (Fin.castLE small.le i)
    change (vertex e E).eval (u i)*p.eval (u i)=(vertex e F).eval (u i)*q.eval (u i) at h
    have zp : p.eval (u i)=0 := (zero_vertex ..).mpr (mem_univ i)
    rw [zp,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (factor_ne N F _)
  have eq : q=p := by
    have dvd : p∣q := by
      let S := univ.map u
      have roots : S.val≤q.roots := val_le_iff_val_subset.mpr (fun z hz => by
        obtain ⟨i,_,rfl⟩ := mem_map.mp (show z∈S from hz)
        exact (mem_roots mon.ne_zero).mpr (root i))
      have v := (S.val.prod_X_sub_C_dvd_iff_le_roots mon.ne_zero).mpr roots
      change (∏z∈S,(X-C z))∣q at v
      simpa only [S,p,vertex,prod_map] using v
    exact eq_of_monic_of_dvd_of_natDegree_le (monic_vertex ..) mon dvd (by simp [p,k,←equal,sz])
  have nz : p.eval (N.node j)≠0 := by
    simp only [p,vertex,eval_prod,eval_sub,eval_X,eval_C,ne_eq,prod_eq_zero_iff,sub_eq_zero]
    rintro ⟨i,_,eq⟩
    have ij := N.node.injective (show N.node j=N.node (Fin.castLE small.le i) from eq)
    have vals := congrArg Fin.val ij
    exact (Nat.ne_of_lt i.isLt) vals.symm
  apply N.separates j
  apply mul_right_cancel₀ nz
  simpa only [eq,y] using coord j

end
end TightJoints.SetTheory.Projected
