import ConvexHoles.RunTriangleWitness
import ConvexHoles.PentagonIslands
import ConvexHoles.RunFirstCertificate

namespace ConvexHoles.DoubleRun
open Finset
open scoped Classical
noncomputable section

def Captures (W : List Witness) (H : Finset ℕ) : Prop :=
  ∀ x a b c : Fin 8, a<b → b<c →
    (x.val<7 ∧ x.val∉H ∧ a.val∈H ∧ b.val∈H ∧ c.val∈H ∨
      x.val∈insert 7 H ∧ a.val∈(insert 7 H).erase x.val ∧
      b.val∈(insert 7 H).erase x.val ∧ c.val∈(insert 7 H).erase x.val) →
    (x.val,a.val,b.val,c.val)∈W

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem upper_captures : Captures upperWitnesses {1,4,5,6} := by unfold Captures; decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem lower_captures : Captures lowerWitnesses {2,3,4,6} := by unfold Captures; decide

/-- If the four marked vertices cannot be extended by the fifth vertex,
one of the tested triangles obstructs either their emptiness or the
convex position of the extension. -/
theorem witnesses_of_no_extension {p : ℕ→Space 2} {V : Finset (Space 2)} (gp : GeneralPosition V)
    (inside : ∀i<8,p i∈V) (ordered : Set.InjOn (fun i=>p i 0) (Set.Iio 8))
    {H : Finset ℕ} (size : H.card=4) (rangeH : H⊆range 7)
    {W : List Witness} (cover : Captures W H)
    (no : ¬(IsHole ((range 7).image p) (H.image p) ∧ ConvexPosition ((insert 7 H).image p))) :
    (W.any (witness (rawTurn 8 p)))=true := by
  by_contra h
  have miss {x a b c : ℕ} (xn : x<8) (an : a<8) (bn : b<8) (cn : c<8)
      (ab : a<b) (bc : b<c) (legal : x<7 ∧ x∉H ∧ a∈H ∧ b∈H ∧ c∈H ∨
      x∈insert 7 H ∧ a∈(insert 7 H).erase x ∧ b∈(insert 7 H).erase x ∧ c∈(insert 7 H).erase x)
      (yes : triangle (rawTurn 8 p) x a b c=true) : False := by
    exact h (List.any_eq_true.mpr ⟨(x,a,b,c),cover ⟨x,xn⟩ ⟨a,an⟩ ⟨b,bn⟩ ⟨c,cn⟩ ab bc legal,yes⟩)
  let K := insert 7 H
  have kB : K⊆range 8 := insert_subset (by decide) (rangeH.trans (range_mono (by decide)))
  have hB : H⊆range 8 := rangeH.trans (range_mono (by decide))
  have kV : K.image p⊆V := by
    intro _ m
    obtain ⟨i,ik,rfl⟩ := mem_image.mp m
    exact inside i (mem_range.mp (kB ik))
  have fresh : 7∉H := fun m=>(lt_irrefl 7) (mem_range.mp (rangeH m))
  have cardK : K.card=5 := by simp [K,fresh,size]
  have pinj {i j : ℕ} (in₁ : i<8) (in₂ : j<8) (eq : p i=p j) : i=j :=
    ordered in₁ in₂ (congrArg (fun z : Space 2=>z 0) eq)
  have cv : ConvexPosition (K.image p) := by
    intro y yy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp yy
    apply (extreme_iff_not_in_erase yy).mpr
    intro ih
    have kx := mem_range.mp (kB hx)
    have same : (K.image p).erase (p x)=(K.erase x).image p := by
      ext z
      constructor
      · intro zm
        obtain ⟨ne,pm⟩ := mem_erase.mp zm
        obtain ⟨i,ik,rfl⟩ := mem_image.mp pm
        exact mem_image_of_mem _ (mem_erase.mpr ⟨fun eq=>ne (congrArg p eq),ik⟩)
      · intro zm
        obtain ⟨i,im,rfl⟩ := mem_image.mp zm
        obtain ⟨ne,ik⟩ := mem_erase.mp im
        exact mem_erase.mpr ⟨fun eq=>ne (pinj (mem_range.mp (kB ik)) kx eq),mem_image_of_mem _ ik⟩
    have eB := (erase_subset x K).trans kB
    obtain ⟨a,am,b,bm,c,cm,ab,bc,yes⟩ := witness_of_hull gp inside ordered eB
      (by rw [card_erase_of_mem hx,cardK]; decide) kx (by simp) (same ▸ ih)
    exact False.elim (miss kx (mem_range.mp (eB am)) (mem_range.mp (eB bm)) (mem_range.mp (eB cm))
      ab bc (.inr ⟨hx,am,bm,cm⟩) yes)
  have mono : H.image p⊆K.image p := image_mono p (subset_insert ..)
  have cv₄ : ConvexPosition (H.image p) := fun y ym=>inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (𝕜:=ℝ) (coe_subset.mpr mono)) ⟨subset_convexHull ℝ _ ym,cv y (mono ym)⟩
  apply no
  refine ⟨⟨image_mono p rangeH,cv₄,Set.disjoint_left.mpr ?_⟩,cv⟩
  intro y ym int_
  obtain ⟨x,im,rfl⟩ := mem_image.mp (show y∈(range 7).image p from ym)
  have x7 := mem_range.mp im
  have out : x∉H := fun xm=>extreme_outside_interior (cv₄ _ (mem_image_of_mem p xm)) int_
  obtain ⟨a,am,b,bm,c,cm,ab,bc,yes⟩ := witness_of_hull gp inside ordered hB (by omega)
    (by omega : x<8) out (interior_subset int_)
  exact miss (by omega) (mem_range.mp (hB am)) (mem_range.mp (hB bm)) (mem_range.mp (hB cm)) ab bc
    (.inl ⟨x7,out,am,bm,cm⟩) yes

end
end ConvexHoles.DoubleRun
