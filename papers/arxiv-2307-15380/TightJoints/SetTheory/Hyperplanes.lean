import TightJoints.SetTheory.FlatSeparation

namespace TightJoints.SetTheory.Projected
open Finset Polynomial
open scoped Classical Polynomial
noncomputable section
variable {V K : Type*} [Field K] {e : V ↪ K} {d n : ℕ}

private theorem vanish_dvd (E : Finset V) {p : K[X]} (pn : p≠0)
    (h : ∀v∈E,p.eval (e v)=0) : vertex e E∣p := by
  classical
  have sub : (E.map e).val≤p.roots := val_le_iff_val_subset.mpr (fun z hz => by
    obtain ⟨v,hv,rfl⟩ := mem_map.mp (show z∈E.map e from hz)
    exact (mem_roots pn).mpr (h v hv))
  have div := ((E.map e).val.prod_X_sub_C_dvd_iff_le_roots pn).mpr sub
  change (∏z∈E.map e,(X-C z))∣p at div
  simpa only [vertex,prod_map] using div

/-- Before projection the hyperplanes impose the equations p(eᵥ)=0 on
monic polynomials of degree n. Their n-wise intersections are exactly the
vertices, and no n+1 hyperplanes have a common point. -/
theorem source_vertices (S : Finset V) (p : K[X]) (mon : p.Monic) (deg : p.natDegree=n)
    (vanish : ∀v∈S,p.eval (e v)=0) :
    S.card≤n ∧ (S.card=n → p=vertex e S) := by
  have div := vanish_dvd S mon.ne_zero vanish
  have le := natDegree_le_of_dvd div mon.ne_zero
  simp only [degree_vertex,deg] at le
  exact ⟨le,fun size => eq_of_monic_of_dvd_of_natDegree_le (monic_vertex ..) mon div
    (by simp only [degree_vertex,deg,size,le_refl])⟩

/-- The projected flat is the image of the indicated intersection of
the original evaluation hyperplanes. This also identifies the realization
as a single linear evaluation map applied simultaneously to all labels. -/
theorem projection_of_intersection (N : Nodes e d) (E : Finset V) (size : E.card≤n) (y : Fin d→K) :
    y∈vertexFlat (r:=n) N E ↔ ∃p : K[X],p.Monic ∧ p.natDegree=n ∧
      (∀v∈E,p.eval (e v)=0) ∧ y=(fun j => p.eval (N.node j)) := by
  rw [mem_flat_iff]
  constructor
  · rintro ⟨q,qm,qs,coord⟩
    refine ⟨vertex e E*q,(monic_vertex ..).mul qm,?_,?_,?_⟩
    · rw [natDegree_mul (monic_vertex ..).ne_zero qm.ne_zero,degree_vertex,qs]; omega
    · intro v hv; rw [eval_mul,(zero_vertex ..).mpr hv,zero_mul]
    · funext i; simpa only [eval_mul] using coord i
  · rintro ⟨p,mon,deg,vans,rfl⟩
    obtain ⟨q,eq⟩ := vanish_dvd E mon.ne_zero vans
    have qm := (monic_vertex e E).of_mul_monic_left (eq ▸ mon)
    have count : q.natDegree=n-E.card := by
      rw [eq,natDegree_mul (monic_vertex ..).ne_zero qm.ne_zero,degree_vertex] at deg
      omega
    exact ⟨q,qm,count,fun i => by simp only [eq,eval_mul]⟩

end
end TightJoints.SetTheory.Projected
