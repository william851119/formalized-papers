import RedBlue.BisectMedian

namespace RedBlue
open ConvexHoles Finset Set Filter
open scoped Classical Topology
noncomputable section

/-- A line through two sample points in general position meets no other sample point. -/
theorem linear_level_pair {P : Finset (Space 2)} (gp : GeneralPosition P)
    {L : Space 2 →ₗ[ℝ] ℝ} (nz : L≠0) {a b : Space 2} (ha : a∈P) (hb : b∈P)
    (diff : a≠b) (level : L b=L a) {x : Space 2} (hx : x∈P) (eq : L x=L a) :
    x=a ∨ x=b := by
  let W := AffineSubspace.mk' a L.ker
  have rank : Module.finrank ℝ W.direction < 2 := by
    rw [AffineSubspace.direction_mk']
    simpa using Submodule.finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (fun h => nz (LinearMap.ker_eq_top.mp h)))
  have mem (p : Space 2) (h : L p=L a) : p∈W := by
    apply AffineSubspace.mem_mk'.mpr
    change L (p-a)=0
    rw [map_sub,h,sub_self]
  by_contra! h
  have sub : ({x,a,b} : Finset _) ⊆ P.filter (·∈W) := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨hx,mem _ eq⟩
    · exact mem_filter.mpr ⟨ha,mem _ rfl⟩
    · exact mem_filter.mpr ⟨hb,mem _ level⟩
  have bound := (Finset.card_le_card sub).trans (gp W rank)
  simp [h.1,h.2,diff] at bound
  omega

/-- For an odd collection of other red points, the median point lies on the
line and there are equally many of the remaining points on either side. -/
theorem bisect_odd_others {P S : Finset (Space 2)} (gp : GeneralPosition P)
    {a : Space 2} (ha : a∈P) (sub : S⊆P) (notA : a∉S) {k : ℕ} (size : S.card=2*k+1) :
    ∃ (L : Space 2 →ₗ[ℝ] ℝ) (q : Space 2), L≠0 ∧ q∈S ∧ L q=L a ∧
      (∀ x∈P, L x=L a → x=a ∨ x=q) ∧
      ((S.erase q).filter (fun x => L x<L a)).card=k ∧
      ((S.erase q).filter (fun x => L a<L x)).card=k := by
  obtain ⟨L,nz,lo,hi,q,hq,tie⟩ := exists_middle_functional S a size
  have unique (x) (hx : x∈P) (e : L x=L a) := linear_level_pair gp nz ha (sub hq)
    (fun eq => notA (eq ▸ hq)) tie hx e
  let U := S.erase q
  have sign (x) (hx : x∈U) : L x≠L a := by
    intro e
    obtain ⟨nq,hs⟩ := mem_erase.mp hx
    exact (unique x (sub hs) e).elim (fun ex => notA (ex ▸ hs)) nq
  have eq : U.filter (fun x => ¬L x<L a) = U.filter (fun x => L a<L x) := by
    apply filter_congr
    intro x hx
    exact ⟨fun h => (le_of_not_gt h).lt_of_ne (sign x hx).symm,fun h => h.not_gt⟩
  have tot := card_filter_add_card_filter_not (s:=U) (fun x => L x<L a)
  rw [eq] at tot
  have count : U.card=2*k := by simp [U,card_erase_of_mem hq,size]
  have low := (Finset.card_le_card (filter_subset_filter (fun x => L x<L a) (erase_subset q S))).trans lo
  have high := (Finset.card_le_card (filter_subset_filter (fun x => L a<L x) (erase_subset q S))).trans hi
  change (U.filter _).card ≤ k at low high
  exact ⟨L,q,nz,hq,tie,unique,by change (U.filter _).card=_; omega,
    by change (U.filter _).card=_; omega⟩

/-- A small positive tilt places a formerly tied point on a chosen side
while preserving all existing strict comparisons with the apex. -/
theorem tilt_line (S : Finset (Space 2)) (a : Space 2) (L K : Space 2 →ₗ[ℝ] ℝ) :
    ∃ t : ℝ, 0<t ∧ ∀ x∈S,
      (L x < L a → (L+t • K) x < (L+t • K) a) ∧
      (L a < L x → (L+t • K) a < (L+t • K) x) := by
  let g (x : Space 2) (t : ℝ) := (L+t • K) x
  have con (x) : Continuous (g x) := by
    change Continuous (fun t : ℝ => L x + t*K x)
    fun_prop
  have same : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : ↥S,
      (L x.val < L a → g x.val t < g a t) ∧
      (L a < L x.val → g a t < g x.val t) := by
    rw [Filter.eventually_all]
    intro x
    have ev (u v : Space 2) : ∀ᶠ t : ℝ in 𝓝 0, L u<L v → g u t<g v t := by
      by_cases h : L u<L v
      · have h' : g u 0<g v 0 := by simpa [g] using h
        exact ((con u).continuousAt.eventually_lt (con v).continuousAt h').mono fun t ht _ => ht
      · exact Filter.Eventually.of_forall fun t ht => (h ht).elim
    exact (ev x.val a).and (ev a x.val)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,ok⟩ := (pos.and (same.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,fun x hx => ok ⟨x,hx⟩⟩

end
end RedBlue
