import RedBlue.HortonVisibility
import ConvexHoles.HexagonNeighborEdge

namespace RedBlue.HortonUpper
open ConvexHoles Finset
open scoped Classical
noncomputable section

def allTriangles (S : Finset Point) : Finset (Finset Point) :=
  (S.powersetCard 3).filter (CleanIn S)

private def triples {m n : ℕ} (s : ℝ) (X : Fin m → Point) (Y : Fin n → Point) :=
  ((visible s X) ×ˢ univ).image (fun p : (Fin m × Fin m) × Fin n =>
    ({X p.1.1,X p.1.2,Y p.2} : Finset Point))

private theorem pair_visible {m n : ℕ} {X : Fin m → Point} {Y : Fin n → Point}
    (inj : Function.Injective X) (apart : ∀ i j, X i ≠ Y j)
    {s : ℝ} (sgn : s=1 ∨ s= -1)
    (face : ∀ i j, i<j → ∀ k, 0<s*planarOrientation (X i) (X j) (Y k))
    (i j : Fin m) (ij : i<j) (k : Fin n)
    (clean : CleanIn (univ.image X ∪ univ.image Y) {X i,X j,Y k}) :
    (i,j) ∈ visible s X := by
  refine mem_visible.mpr ⟨ij,?_⟩
  intro w iw wj
  by_contra! pos
  have one := face i w iw k
  have two := face w j wj k
  have inside : X w ∈ convexHull ℝ ({X i,X j,Y k}:Set Point) := by
    refine (Hexagon.signed_triangle sgn (face i j ij k)).mpr ⟨pos.le,?_,?_⟩
    · change 0 ≤ s*planarOrientation (X j) (Y k) (X w)
      rw [←orientation_cyclic (X w) (X j) (Y k)]
      exact two.le
    · change 0 ≤ s*planarOrientation (Y k) (X i) (X w)
      rw [orientation_cyclic]
      exact one.le
  have h := clean (X w) (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    (by simpa only [coe_insert,coe_singleton] using inside)
  simp only [mem_insert,mem_singleton] at h
  exact (h.resolve_left (inj.ne iw.ne')).elim (inj.ne wj.ne) (apart w k)

private theorem mixed_mem {m n : ℕ} {X : Fin m → Point} {Y : Fin n → Point}
    (inj : Function.Injective X) (apart : ∀ i j, X i ≠ Y j)
    {s : ℝ} (sgn : s=1 ∨ s= -1)
    (face : ∀ i j, i<j → ∀ k, 0<s*planarOrientation (X i) (X j) (Y k))
    {A : Finset Point} (clean : CleanIn (univ.image X ∪ univ.image Y) A)
    {a b c : Point} (ax : a ∈ univ.image X) (bx : b ∈ univ.image X) (cy : c ∈ univ.image Y)
    (ab : a≠b) (shape : A={a,b,c}) : A ∈ triples s X Y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ax
  obtain ⟨j,_,rfl⟩ := mem_image.mp bx
  obtain ⟨k,_,rfl⟩ := mem_image.mp cy
  have ne : i≠j := fun h => ab (congrArg X h)
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact mem_image.mpr ⟨((i,j),k),mem_product.mpr ⟨pair_visible inj apart sgn face i j ij k (shape ▸ clean),mem_univ _⟩,shape.symm⟩
  · have shape' : A={X j,X i,Y k} := shape.trans (Finset.insert_comm ..)
    exact mem_image.mpr ⟨((j,i),k),mem_product.mpr ⟨pair_visible inj apart sgn face j i ji k (shape' ▸ clean),mem_univ _⟩,shape'.symm⟩

private theorem child_mem {U V A : Finset Point} (h : A∈allTriangles (U∪V)) (sub : A⊆U) :
    A∈allTriangles U := by
  obtain ⟨hA,clean⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp hA).2⟩,
    fun x hx => clean x (mem_union_left _ hx)⟩

/-- An empty triangle either lies in one child or has a visible edge in the
child containing two of its vertices. -/
private theorem split_triangles {m n : ℕ} (X : Fin m → Point) (Y : Fin n → Point)
    (injX : Function.Injective X) (injY : Function.Injective Y) (apart : ∀ i j, X i ≠ Y j)
    (low : DeepBelow X Y) :
    (allTriangles (univ.image X ∪ univ.image Y)).card ≤
      (allTriangles (univ.image X)).card + (allTriangles (univ.image Y)).card +
        (visible 1 X).card*n + (visible (-1) Y).card*m := by
  let U := univ.image X
  let V := univ.image Y
  have cap (s : ℝ) {a b : ℕ} (P : Fin a → Point) (Q : Fin b → Point) :
      (triples s P Q).card ≤ (visible s P).card*b := by
    simpa only [triples,card_product,card_univ,Fintype.card_fin] using
      (card_image_le : (triples s P Q).card ≤ ((visible s P) ×ˢ (univ : Finset (Fin b))).card)
  have sub : allTriangles (U∪V) ⊆ allTriangles U ∪ allTriangles V ∪ triples 1 X Y ∪ triples (-1) Y X := by
    intro A hA
    by_cases allU : A ⊆ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (child_mem hA allU)))
    by_cases allV : A ⊆ V
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (child_mem ((union_comm U V) ▸ hA) allV)))
    obtain ⟨pts,cl⟩ := mem_filter.mp hA
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp pts
    have normal (a b c : Point) (ab : a≠b) (au : a∈U) (bu : b∈U) (cv : c∈V) (eq : A={a,b,c}) :
        A∈triples 1 X Y := mixed_mem injX apart (Or.inl rfl)
      (by simpa only [one_mul] using low.1) cl au bu cv ab eq
    have reverse (a b c : Point) (ab : a≠b) (av : a∈V) (bv : b∈V) (cu : c∈U) (eq : A={a,b,c}) :
        A∈triples (-1) Y X := mixed_mem injY (fun i j => (apart j i).symm) (Or.inr rfl)
      (by simpa only [neg_one_mul,neg_pos] using low.2) ((union_comm U V) ▸ cl) av bv cu ab eq
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp sz
    have ma : a∈A := eq ▸ (mem_insert_self ..)
    have mb : b∈A := eq ▸ (by simp : b ∈ ({a,b,c}:Finset Point))
    have mc : c∈A := eq ▸ (by simp : c ∈ ({a,b,c}:Finset Point))
    simp only [mem_union]
    rcases mem_union.mp (sub ma) with aU|aV <;>
      rcases mem_union.mp (sub mb) with bU|bV <;>
      rcases mem_union.mp (sub mc) with cU|cV
    · apply False.elim ∘ allU
      rw [eq]
      intro x hx
      rcases (show x=a ∨ x=b ∨ x=c by simpa using hx) with rfl|rfl|rfl <;> assumption
    · exact Or.inl (Or.inr (normal a b c ab aU bU cV eq))
    · exact Or.inl (Or.inr (normal a c b ac aU cU bV (eq.trans (by ext; simp; tauto))))
    · exact Or.inr (reverse b c a bc bV cV aU (eq.trans (by ext; simp; tauto)))
    · exact Or.inl (Or.inr (normal b c a bc bU cU aV (eq.trans (by ext; simp; tauto))))
    · exact Or.inr (reverse a c b ac aV cV bU (eq.trans (by ext; simp; tauto)))
    · exact Or.inr (reverse a b c ab aV bV cU eq)
    · apply False.elim ∘ allV
      rw [eq]
      intro x hx
      rcases (show x=a ∨ x=b ∨ x=c by simpa using hx) with rfl|rfl|rfl <;> assumption
  have h₁ := card_union_le (allTriangles U) (allTriangles V)
  have h₂ := card_union_le (allTriangles U ∪ allTriangles V) (triples 1 X Y)
  have h₃ := card_union_le (allTriangles U ∪ allTriangles V ∪ triples 1 X Y) (triples (-1) Y X)
  have := card_le_card sub
  have h₄ := cap 1 X Y
  have h₅ := cap (-1) Y X
  change (allTriangles (U∪V)).card ≤ (allTriangles U).card + (allTriangles V).card + _ + _
  omega

private theorem split_bound {m n : ℕ} (X : Fin m → Point) (Y : Fin n → Point)
    (injX : Function.Injective X) (injY : Function.Injective Y) (apart : ∀ i j, X i ≠ Y j)
    (hx : PlanarHorton X) (hy : PlanarHorton Y) (low : DeepBelow X Y)
    (bx : (allTriangles (univ.image X)).card ≤ 2*m^2)
    (by' : (allTriangles (univ.image Y)).card ≤ 2*n^2) :
    (allTriangles (univ.image X ∪ univ.image Y)).card ≤ 2*(m+n)^2 := by
  calc
    _ ≤ _ := split_triangles X Y injX injY apart low
    _ ≤ 2*m^2+2*n^2+(2*m)*n+(2*n)*m := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bx by')
        (Nat.mul_le_mul_right n (visible_bound hx 1 one_ne_zero)))
        (Nat.mul_le_mul_right m (visible_bound hy (-1) (by norm_num)))
    _ = _ := by ring

/-- A recursive Horton set of n points has at most 2n² empty triangles. -/
theorem allTriangles_bound {n : ℕ} {H : Fin n → Point} (horton : PlanarHorton H) :
    (allTriangles (univ.image H)).card ≤ 2*n^2 := by
  induction horton with
  | @small n H small ord =>
    have empty : allTriangles (univ.image H) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
      have cap : (univ.image H).card ≤ n := by simpa using (card_image_le (s := univ) (f := H))
      have := (card_le_card sub).trans cap
      omega
    simp [empty]
  | @split n H size ord ev od sep ihE ihO =>
    let X := H ∘ @evenPosition n
    let Y := H ∘ @oddPosition n
    have inj : Function.Injective H := fun i j e => ord.injective (congrArg (fun p : Point => p 0) e)
    have ix : Function.Injective X := inj.comp (slot_mono n false).injective
    have iy : Function.Injective Y := inj.comp (slot_mono n true).injective
    have apart (i j) : X i ≠ Y j := by
      intro h
      have eq := congrArg Fin.val (inj h)
      change 2*i.val=2*j.val+1 at eq
      omega
    have cover : univ.image H = univ.image X ∪ univ.image Y := by
      ext p
      constructor
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        rcases slot_cases false i with ⟨k,rfl⟩|⟨k,rfl⟩
        · exact mem_union_left _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩)
      · intro h
        rcases mem_union.mp h with left|right
        · obtain ⟨k,_,rfl⟩ := mem_image.mp left
          exact mem_image_of_mem H (mem_univ (evenPosition k))
        · obtain ⟨k,_,rfl⟩ := mem_image.mp right
          exact mem_image_of_mem H (mem_univ (oddPosition k))
    rw [cover]
    rcases sep with low|high
    · convert split_bound X Y ix iy apart ev od low ihE ihO using 1
      congr 2
      omega
    · rw [union_comm]
      convert split_bound Y X iy ix (fun j i => (apart i j).symm) od ev high ihO ihE using 1
      congr 2
      omega

end
end RedBlue.HortonUpper
