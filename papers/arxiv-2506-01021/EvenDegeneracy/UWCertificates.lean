import EvenDegeneracy.UWGrid
import EvenDegeneracy.UWTransform

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {s N Q : ℕ}

theorem star_mono {v : V} {S T : Finset V} (h : S⊆T) : star v S⊆star v T := by
  intro e he
  obtain ⟨w,hw,eq⟩ := (mem_star ..).mp he
  exact (mem_star ..).mpr ⟨w,h hw,eq⟩

omit [DecidableEq V] in
theorem same_leaf {v x y : V} (eq : s(v,x)=s(v,y)) : x=y := by
  rcases Sym2.eq_iff.mp eq with eq|eq
  · exact eq.2
  · exact eq.2.trans eq.1

theorem star_sdiff (v : V) (S T : Finset V) : star v S \ star v T = star v (S\T) := by
  ext e
  rw [mem_sdiff,mem_star,mem_star,mem_star]
  constructor
  · rintro ⟨⟨x,hx,eq⟩,neg⟩
    exact ⟨x,mem_sdiff.mpr ⟨hx,fun ht=>neg ⟨_,ht,eq⟩⟩,eq⟩
  · rintro ⟨x,hx,eq⟩
    refine ⟨⟨x,(mem_sdiff.mp hx).1,eq⟩,?_⟩
    rintro ⟨y,hy,eqy⟩
    exact (mem_sdiff.mp hx).2 ((same_leaf (eq.symm.trans eqy)).symm ▸ hy)

theorem stars_separate {v w : V} {S T : Finset V}
    (same : v=w → Disjoint S T) (cross : v≠w → w∈S → v∉T) : Disjoint (star v S) (star w T) := by
  apply disjoint_left.mpr
  intro e h g
  obtain ⟨x,hx,ex⟩ := (mem_star ..).mp h
  obtain ⟨y,hy,ey⟩ := (mem_star ..).mp g
  by_cases eq : v=w
  · subst w
    exact disjoint_left.mp (same rfl) hx ((same_leaf (ex.symm.trans ey)).symm ▸ hy)
  · rcases Sym2.eq_iff.mp (ex.symm.trans ey) with he|he
    · exact eq he.1
    · exact cross eq (he.2 ▸ hx) (he.1.symm ▸ hy)

namespace Grid
variable (D : Grid V s N Q)

theorem nested (j k : D.Key) (hk : D.next j=some k) : D.original k⊆D.original j := by
  unfold next at hk
  split at hk
  · rename_i h
    obtain rfl := Option.some.inj hk
    apply star_mono
    exact fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (Nat.le_add_right _ s).trans (mem_filter.mp hx).2⟩
  · contradiction

theorem difference_eq (j : D.Key) : rowDifference D.next D.original j=D.difference j := by
  by_cases h : D.Later j
  · simp only [rowDifference,next,dif_pos h,difference,if_pos h,original,following,start,center,star_sdiff]
    congr 1
    ext x
    simp [alive,slice]
    grind
  · simp [rowDifference,next,h,difference]

theorem slice_earlier {k : D.Key} (h : D.Later k) {v : V} (hv : v∈D.slice (D.start k)) :
    D.time v < D.time (D.center k) := (mem_filter.mp hv).2.2.trans_le h.2

theorem cert_inside (k : D.Key) : D.cert k⊆D.difference k := by
  by_cases h : D.Later k
  · simp [cert,h]
  · simp only [cert,difference,if_neg h,original]
    apply star_mono
    intro x hx
    refine mem_filter.mpr ⟨D.reserve_sub hx,?_⟩
    rw [D.time_reserve hx]
    have lt := k.val.1.isLt
    have := D.visits_le
    change k.val.1.val≤N
    omega

theorem cert_card (k : D.Key) : min s D.reserve.card≤(D.cert k).card := by
  by_cases h : D.Later k
  · have absent : D.center k∉D.slice (D.start k) := fun hx=>(lt_irrefl _) (D.slice_earlier h hx)
    simp [cert,difference,h,star_card,erase_eq_of_notMem absent,D.slice_card k h]
  · simp [cert,h,star_card,erase_eq_of_notMem (D.center_not_reserve k)]

theorem cert_separate (j k : D.Key) (ne : j≠k) (order : D.Later j → D.Later k) :
    Disjoint (D.cert j) (D.difference k) := by
  by_cases hj : D.Later j
  · have hk := order hj
    simp only [cert,difference,if_pos hj,if_pos hk]
    apply stars_separate
    · intro same
      apply disjoint_left.mpr
      intro x hx hy
      have lj := (mem_filter.mp hx).2
      have lk := (mem_filter.mp hy).2
      rcases lt_trichotomy (D.start j) (D.start k) with lt|eq|lt
      · have := D.spacing same lt; omega
      · exact ne (D.key_eq same eq)
      · have := D.spacing same.symm lt; omega
    · intro _ hin hback
      exact (lt_asymm (D.slice_earlier hj hin)) (D.slice_earlier hk hback)
  · rw [cert,if_neg hj]
    by_cases hk : D.Later k
    · rw [difference,if_pos hk]
      apply stars_separate
      · intro _; apply disjoint_left.mpr
        intro x hx hy
        have := (mem_filter.mp hy).2.2
        rw [D.time_reserve hx] at this
        have := hk.1; have := D.visits_le
        omega
      · exact fun _ hin=>False.elim (D.center_not_reserve k hin)
    · rw [difference,if_neg hk]
      apply stars_separate
      · intro same
        exfalso
        rcases lt_trichotomy (D.start j) (D.start k) with lt|eq|lt
        · have le := D.spacing same lt
          exact hj ⟨le.trans_lt k.val.1.isLt,le.trans (same ▸ k.property.2.2)⟩
        · exact ne (D.key_eq same eq)
        · have le := D.spacing same.symm lt
          exact hk ⟨le.trans_lt j.val.1.isLt,le.trans (same.symm ▸ j.property.2.2)⟩
      · exact fun _ hin=>False.elim (D.center_not_reserve k hin)

end Grid
end
end EvenDegeneracy.UW
