import ConvexHoles.WedgeOrder
import ConvexHoles.SignatureCoordinates
import Mathlib.Data.Finset.Sort

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- A consecutive pair of slopes in the remaining open half-plane belongs
to a four-ray interval, including when it is the first or last pair. -/
theorem four_consecutive_slopes (S : Finset ℝ) (enough : 4≤S.card) {u v : ℝ}
    (us : u∈S) (vs : v∈S) (uv : u<v)
    (gap : ∀ x∈S,u≤x → x≤v → x=u ∨ x=v) :
    ∃ a : Fin 4 → ℝ,StrictMono a ∧ (∀ i,a i∈S) ∧
      (∀x∈S,a 0≤x → x≤a 3 → ∃i,a i=x) ∧
      ∃ i : Fin 3,a i.castSucc=u ∧ a i.succ=v := by
  let e := S.orderIsoOfFin rfl
  let p := e.symm ⟨u,us⟩
  let q := e.symm ⟨v,vs⟩
  have ep : (e p:ℝ)=u := congrArg Subtype.val (e.apply_symm_apply _)
  have eq : (e q:ℝ)=v := congrArg Subtype.val (e.apply_symm_apply _)
  have pq : p<q := e.lt_iff_lt.mp (show (e p:ℝ)<(e q:ℝ) by rwa [ep,eq])
  have next : q.val=p.val+1 := by
    by_contra! other
    let j : Fin S.card := ⟨p.val+1,by have := q.isLt; change p.val<q.val at pq; omega⟩
    have pj : p<j := Nat.lt_succ_self _
    have jq : j<q := by change p.val+1<q.val; change p.val<q.val at pq; omega
    have l : (e p:ℝ)<e j := e.strictMono pj
    have r : (e j:ℝ)<e q := e.strictMono jq
    rw [ep] at l
    rw [eq] at r
    exact (gap (e j) (e j).2 l.le r.le).elim (ne_of_gt l) r.ne
  let start := min p.val (S.card-4)
  have last : start+3<S.card := by dsimp [start]; omega
  let idx (i : Fin 4) : Fin S.card := ⟨start+i.val,by have := i.isLt; omega⟩
  let a (i : Fin 4) : ℝ := e (idx i)
  have strict : StrictMono a := fun i j ij => e.strictMono (show idx i < idx j from Nat.add_lt_add_left ij start)
  refine ⟨a,strict,fun i => (e (idx i)).2,?_,?_⟩
  · intro x xs l r
    let b := e.symm ⟨x,xs⟩
    have eb : (e b:ℝ)=x := congrArg Subtype.val (e.apply_symm_apply _)
    rw [←eb] at l r
    have low : idx 0≤b := e.le_iff_le.mp l
    have high : b ≤ idx 3 := e.le_iff_le.mp r
    change start+0≤b.val at low
    change b.val≤start+3 at high
    let i : Fin 4 := ⟨b.val-start,by omega⟩
    have ii : idx i=b := Fin.ext (show start+(b.val-start)=b.val by omega)
    exact ⟨i, by simpa only [a,ii] using eb⟩
  · have cap : p.val+1<S.card := next ▸ q.isLt
    let i : Fin 3 := ⟨p.val-start,by dsimp [start]; omega⟩
    have ip : idx i.castSucc=p := Fin.ext (by change start+(p.val-start)=p.val; dsimp [start]; omega)
    have iq : idx i.succ=q := Fin.ext (by change start+(p.val-start+1)=q.val; dsimp [start]; omega)
    exact ⟨i,by simpa only [a,ip] using ep,by simpa only [a,iq] using eq⟩

/-- Inclusion of the two boundary rays gives inclusion of the closed sectors. -/
theorem planarWedge_subset_of_endpoints {c a b u v : Space 2}
    (hu : u∈planarWedge c a b) (hv : v∈planarWedge c a b) :
    planarWedge c u v ⊆ planarWedge c a b := by
  obtain ⟨r,s,r₀,s₀,rfl⟩ := hu
  obtain ⟨t,l,t₀,l₀,rfl⟩ := hv
  rintro x ⟨i,j,i₀,j₀,rfl⟩
  refine ⟨i*r+j*t,i*s+j*l,by positivity,by positivity,?_⟩
  module

theorem critical_wedge_image (E : Space 2 ≃ₗ[ℝ] Space 2) (c a b x : Space 2) :
    E x ∈ planarWedge (E c) (E a) (E b) ↔ x∈planarWedge c a b := by
  constructor
  · rintro ⟨r,s,hr,hs,eq⟩
    exact ⟨r,s,hr,hs,E.injective (by simpa using eq)⟩
  · rintro ⟨r,s,hr,hs,rfl⟩
    exact ⟨r,s,hr,hs,by simp⟩

end
end ConvexHoles
