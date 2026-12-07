import ConvexHoles.DoubleRunIncreasing
import ConvexHoles.CriticalWedgeSums

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The actual right-vertex set of a sector is reflected to the sector
with the reversed index, preserving which two points are at its ends. -/
theorem flipHeight_fiber {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) {i : ℕ} (idx : i≤(forwardRays A c).card) :
    wedgeOccupants (A.image flipHeight) (B.image flipHeight) (flipHeight c) ((forwardRays A c).card-i)
      =(wedgeOccupants A B c i).image flipHeight := by
  ext y
  constructor
  · intro mem
    obtain ⟨yb,rev⟩ := mem_filter.mp mem
    obtain ⟨b,bb,rfl⟩ := mem_image.mp yb
    have sum := flipHeight_index gp ca bb sep
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bb,by omega⟩,rfl⟩
  · intro mem
    obtain ⟨b,bi,rfl⟩ := mem_image.mp mem
    obtain ⟨bb,orig⟩ := mem_filter.mp bi
    have sum := flipHeight_index gp ca bb sep
    exact mem_filter.mpr ⟨mem_image_of_mem _ bb,by omega⟩

/-- The nearer and farther members of a double right sector. -/
theorem sorted_double_points {A B D : Finset (Space 2)} (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _))
    (sub : D⊆B) (card : D.card=2) : ∃p q : Space 2,D={p,q} ∧ q 0<p 0 := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp card
  have xm : x∈D := by simp [eq]
  have ym : y∈D := by simp [eq]
  have diff : x 0≠y 0 := fun e=>ne (xinj (mem_union_right A (sub xm)) (mem_union_right A (sub ym)) e)
  exact (lt_or_gt_of_ne diff).elim (fun lt=>⟨y,x,eq.trans (Finset.pair_comm ..),lt⟩) (fun gt=>⟨x,y,eq,gt⟩)

/-- Claim 12.3 in index form. The adjacent singleton fixes the next
right point and an actual occupant of the third sector is required. -/
def FirstDoubleSide (A B : Finset (Space 2)) (c : Space 2) : Prop :=
  ∀i : ℕ,i+2≤(forwardRays A c).card → ∀p q r s : Space 2,wedgeOccupants A B c i={p,q} →
    q 0<p 0 → wedgeOccupants A B c (i+1)={r} → s∈wedgeOccupants A B c (i+2) →
    planarOrientation q p r<0

/-- Orienting a marked run so that the farther member of its last double
is beyond the farther member of its first double yields a contradiction. -/
private theorem increasing_endpoints {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (six : 6≤B.card) (seed : FirstDoubleSide A B c) {i j : ℕ} (span : i+1<j) (fit : j≤(forwardRays A c).card)
    {p q r s : Space 2} (first : wedgeOccupants A B c i={p,q}) (qleft : q 0<p 0)
    (singleton : ∀k,i<k → k<j → (wedgeOccupants A B c k).card=1)
    (last : wedgeOccupants A B c j={r,s}) (rleft : r 0<s 0) (far : p 0<s 0) : False := by
  let D (k : ℕ) := wedgeOccupants A B c k
  let b (k : ℕ) := if h : ∃z : Space 2,D k={z} then h.choose else c
  have single (k) (lo : i<k) (hi : k<j) : D k={b k} := by
    have ex := Finset.card_eq_one.mp (singleton k lo hi)
    change D k={if h : ∃z : Space 2,D k={z} then h.choose else c}
    rw [dif_pos ex]
    exact ex.choose_spec
  have occupied : (D (i+2)).Nonempty := by
    by_cases edge : i+2=j
    · change (wedgeOccupants A B c (i+2)).Nonempty
      rw [edge,last]
      exact ⟨r,mem_insert_self ..⟩
    · rw [single _ (by omega) (by omega)]
      exact singleton_nonempty _
  obtain ⟨v,vm⟩ := occupied
  have neg := seed i (by omega) p q (b (i+1)) v first qleft (single _ (by omega) span) vm
  have pos : 0<planarOrientation p q (b (i+1)) := by
    rw [orientation_cyclic p q _,orientation_swap q p _]
    linarith
  obtain ⟨F⟩ := forward_order (generalPosition_subset gp (subset_union_left (s₁:=A) (s₂:=B))) ca
  exact F.increasing_double_run gp sep no xinj ca inner outer span fit six b first qleft single last rleft far pos

/-- The nonadjacent part of Lemma 12. Reflection reverses the run without
changing the horizontal ordering of the two farthest right vertices. -/
theorem nonadjacent_double_run {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (six : 6≤B.card) (seed : FirstDoubleSide A B c)
    (reversedSeed : FirstDoubleSide (A.image flipHeight) (B.image flipHeight) (flipHeight c))
    {i j : ℕ} (span : i+1<j) (fit : j≤(forwardRays A c).card)
    (firstSize : (wedgeOccupants A B c i).card=2) (lastSize : (wedgeOccupants A B c j).card=2)
    (single : ∀k,i<k → k<j → (wedgeOccupants A B c k).card=1) : False := by
  let E := flipHeight
  let N := (forwardRays A c).card
  obtain ⟨p,q,first,qp⟩ := sorted_double_points (D:=wedgeOccupants A B c i) xinj (filter_subset ..) firstSize
  obtain ⟨s,r,last,sr⟩ := sorted_double_points (D:=wedgeOccupants A B c j) xinj (filter_subset ..) lastSize
  have pp : p∈wedgeOccupants A B c i := by rw [first];exact mem_insert_self ..
  have ss : s∈wedgeOccupants A B c j := by rw [last];exact mem_insert_self ..
  have diff : p 0≠s 0 := by
    intro eq
    have same := xinj (mem_union_right A (mem_filter.mp pp).1) (mem_union_right A (mem_filter.mp ss).1) eq
    have pi := (mem_filter.mp pp).2
    have sj := (mem_filter.mp ss).2
    rw [same] at pi
    omega
  rcases lt_or_gt_of_ne diff with forward|backward
  · exact increasing_endpoints gp sep no xinj ca inner outer six seed span fit first qp single
      (last.trans (Finset.pair_comm ..)) sr forward
  let A' := A.image E
  let B' := B.image E
  have card : (forwardRays A' (E c)).card=N := by
    simp [A',E,N,flipHeight_forward,card_image_of_injective _ flipHeight.injective]
  have g : GeneralPosition (A'∪B') := by rw [show A'∪B'=(A∪B).image E from (image_union ..).symm];exact generalPosition_linear_image _ _ gp
  have sep' (x) (xa : x∈A') (y) (yb : y∈B') : x 0<y 0 := by
    obtain ⟨a,aa,rfl⟩ := mem_image.mp xa
    obtain ⟨b,bb,rfl⟩ := mem_image.mp yb
    exact sep a aa b bb
  have inj : Set.InjOn (fun x : Space 2=>x 0) (A'∪B':Finset _) := by
    intro x hx y hy eq
    rw [show A'∪B'=(A∪B).image E from (image_union ..).symm] at hx hy
    obtain ⟨a,ma,rfl⟩ := mem_image.mp hx
    obtain ⟨b,mb,rfl⟩ := mem_image.mp hy
    exact congrArg E (xinj ma mb eq)
  have out' (x) (xa : x∈A') (xf : E c 0<x 0) : x∈(convexHull ℝ (A':Set _)).extremePoints ℝ := by
    obtain ⟨a,aa,rfl⟩ := mem_image.mp xa
    exact (extreme_linear_iff E A _).mpr (outer a aa xf)
  have fit' : j≤N := fit
  have start : wedgeOccupants A' B' (E c) (N-j)={E s,E r} := by rw [flipHeight_fiber gp ca sep fit,last]; simp [E]
  have finish : wedgeOccupants A' B' (E c) (N-i)={E q,E p} := by rw [flipHeight_fiber gp ca sep (by omega),first];simp [Finset.pair_comm,E]
  apply increasing_endpoints g sep' (no_divided_holes_linear E no) inj (mem_image_of_mem _ ca)
    (fun ex=>inner ((extreme_linear_iff E A c).mp ex)) out' (by simpa [B',card_image_of_injective _ E.injective] using six)
    reversedSeed (i:=N-j) (j:=N-i) (by omega) (card ▸ Nat.sub_le ..) start sr _ finish qp backward
  intro k lo hi
  rw [flipHeight_occupants gp ca sep (i:=k) (by change k≤N;omega)]
  apply single <;> change _ < _ <;> omega

end
end ConvexHoles
