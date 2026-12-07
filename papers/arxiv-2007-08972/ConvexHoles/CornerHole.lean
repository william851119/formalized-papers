import ConvexHoles.OmittedRemark

namespace ConvexHoles
open Set Finset
open scoped Classical Topology
noncomputable section

def ordinate (d m i : ℕ) (x : BinaryWord m) : ℝ :=
  bitHeight (pointWeight d m i) m x.val

theorem ordinate_strictMono (d m i : ℕ) : StrictMono (ordinate d m i) := by
  cases i with
  | zero => exact firstHeight_strictMono m
  | succ i => exact bitHeight_strictMono _ (coordinateWeight_super _ _) m

theorem hortonPoint_ordinate {d m : ℕ} (x : BinaryPoint (d+1) m) (i : Fin (d+1)) :
    hortonPoint d m x i=ordinate d m i.val (x i) := by
  rw [hortonPoint_coordinate,ordinate,bitHeight_eq_sum]

def lowWord (m : ℕ) (b : Bool) : BinaryWord (m+1) :=
  ⟨b.toNat,by cases b <;> simp⟩

private theorem lowWord_injective (m : ℕ) : Function.Injective (lowWord m) := by
  intro x y h
  have j := congrArg Fin.val h
  cases x <;> cases y <;> simp_all [lowWord]

private theorem lowWord_lt (m : ℕ) : lowWord m false<lowWord m true := Nat.zero_lt_one

def cornerIndex (d m : ℕ) : (Fin (d+1) → Bool) ↪ BinaryPoint (d+1) (m+1) :=
  ⟨fun b i => lowWord m (b i),fun _ _ h => funext fun i => lowWord_injective m (congrFun h i)⟩

def cornerWords (d m : ℕ) : Finset (BinaryPoint (d+1) (m+1)) := Finset.univ.map (cornerIndex d m)

theorem cornerWords_card (d m : ℕ) : (cornerWords d m).card=2^(d+1) := by simp [cornerWords]

private theorem endpoint_eq {a b u v x l h : ℝ} (ha : 0<a) (hb : 0<b) (sum : a+b=1)
    (hu : u∈Icc l h) (hv : v∈Icc l h) (endpt : x=l ∨ x=h) (eq : a*u+b*v=x) : u=x := by
  rcases endpt with rfl|rfl
  · by_contra ne_
    have pos := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hu.1 (Ne.symm ne_)))
    nlinarith only [pos,mul_nonneg hb.le (sub_nonneg.mpr hv.1),eq,congrArg (·*x) sum]
  · by_contra ne_
    have pos := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hu.2 ne_))
    nlinarith only [pos,mul_nonneg hb.le (sub_nonneg.mpr hv.2),eq,congrArg (·*x) sum]

/-- The corners with all coordinate words 0 or 1 form an empty box even
when all other points of the binary construction are present. -/
theorem corner_hole {d m : ℕ} (Y : Finset (BinaryPoint (d+1) (m+1)))
    (sub : cornerWords d m⊆Y) :
    ∃ A : Finset (Space (d+1)), A.card=2^(d+1) ∧ IsHole (Y.image (hortonPoint d (m+1))) A := by
  let P := hortonPoint d (m+1)
  let A := (cornerWords d m).image P
  let lo (i : Fin (d+1)) := ordinate d (m+1) i.val (lowWord m false)
  let hi (i : Fin (d+1)) := ordinate d (m+1) i.val (lowWord m true)
  have lh (i : Fin (d+1)) : lo i<hi i := ordinate_strictMono d (m+1) i.val (lowWord_lt m)
  have boundary {x : Space (d+1)} (hx : x∈A) (i : Fin (d+1)) : x i=lo i ∨ x i=hi i := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hw

    simp only [P,hortonPoint_ordinate]
    change ordinate _ _ _ (lowWord m (b i))=_ ∨ ordinate _ _ _ (lowWord m (b i))=_
    cases b i <;> simp [lo,hi]
  have box (i : Fin (d+1)) : convexHull ℝ (A : Set (Space (d+1)))⊆
      EuclideanSpace.proj i ⁻¹' Icc (lo i) (hi i) := by
    apply convexHull_min _ ((convex_Icc ..).linear_preimage (EuclideanSpace.proj i).toLinearMap)
    intro x hx
    change x i∈Set.Icc _ _
    rcases boundary hx i with eq|eq <;> rw [eq] <;> simp [(lh i).le]
  refine ⟨A,?_,Finset.image_mono P sub,?_,?_⟩
  · rw [show A=(cornerWords d m).image P from rfl,Finset.card_image_of_injective _ (hortonPoint_injective ..)]
    exact cornerWords_card d m
  · intro x hx
    apply mem_extremePoints_iff_left.mpr
    refine ⟨subset_convexHull ℝ _ hx,?_⟩
    intro u hu v hv ins
    obtain ⟨a,b,ha,hb,sum,eq⟩ := ins
    ext i
    apply endpoint_eq ha hb sum (box i hu) (box i hv) (boundary hx i)
    exact congrArg (fun v : Space (d+1) => v i) eq
  · apply Set.disjoint_left.mpr
    intro x hx inside
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    let i : Fin (d+1) := 0
    have ins := interior_mono (box i) inside
    have onto : Function.Surjective (EuclideanSpace.proj (𝕜:=ℝ) i) := fun r =>
      ⟨EuclideanSpace.single i r,by simp [EuclideanSpace.proj,EuclideanSpace.single_apply]⟩
    rw [ContinuousLinearMap.interior_preimage _ onto,interior_Icc] at ins
    change lo i<hortonPoint d (m+1) w i ∧ hortonPoint d (m+1) w i<hi i at ins
    rw [hortonPoint_ordinate] at ins
    have order := ordinate_strictMono d (m+1) i.val
    have l := order.lt_iff_lt.mp ins.1
    have h := order.lt_iff_lt.mp ins.2
    change 0<(w i).val at l
    change (w i).val<1 at h
    omega

end
end ConvexHoles
