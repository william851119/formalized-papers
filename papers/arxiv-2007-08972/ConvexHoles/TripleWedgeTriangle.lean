import ConvexHoles.TripleWedgeFinite
import ConvexHoles.TripleWedgeRealization
import ConvexHoles.TripleWedgeProjection
import ConvexHoles.TripleWedgeOrder

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

private theorem reverse_three {α : Type*} (a b c : α) : ({a,b,c}:Set α)={c,b,a} := by
  ext p
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

/-- Claim 22.2 for an actual divided planar set. The first three B points
in the wedge are x,y,z and s is an earlier B point outside that wedge. -/
theorem earlier_outsider_triangle {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (no : ¬(dividedHoles A B).Nonempty) (h : Space 2 →ₗ[ℝ] ℝ)
    (inj : Set.InjOn h ((A∪B : Finset _):Set _)) (sep : ∀a∈A,∀b∈B,h a<h b)
    {c u v x y z s : Space 2} (hc : c∈A) (hu : u∈A) (hv : v∈A)
    (hx : x∈B) (hy : y∈B) (hz : z∈B) (hs : s∈B)
    (ori : 0<planarOrientation c u v) (wx : x∈planarWedge c u v) (wy : y∈planarWedge c u v)
    (wz : z∈planarWedge c u v) (wo : s∉planarWedge c u v)
    (xy : h x<h y) (yz : h y<h z) (sz : h s<h z)
    (adj : ∀a∈A,a∈planarWedge c u v → a=c ∨ a=u ∨ a=v)
    (first : ∀b∈B,b∈planarWedge c u v → h b≤h z → b=x ∨ b=y ∨ b=z) :
    y∈convexHull ℝ ({x,z,s}:Set _) := by
  let T : Finset (Space 2) := {c,u,v,x,y,z,s}
  have av {a} (ha : a∈A) : a∈A∪B := mem_union_left _ ha
  have bv {b} (hb : b∈B) : b∈A∪B := mem_union_right _ hb
  have sub : T⊆A∪B := by
    intro w hw
    simp only [T,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | apply av; assumption | apply bv; assumption
  have dis {a b} (aA : a∈A) (bB : b∈B) : a≠b := fun e => (sep a aA b bB).ne (congrArg h e)
  have abc : c≠u ∧ c≠v ∧ u≠v := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [planarOrientation,mul_comm] at ori
  have non {a b} (lt : h a<h b) : a≠b := fun eq => lt.ne (congrArg h eq)
  have xs : x≠s := fun eq => wo (eq ▸ wx)
  have ys : y≠s := fun eq => wo (eq ▸ wy)
  have size : T.card=7 := by
    simp [T,abc.1,abc.2.1,abc.2.2,dis hc hx,dis hu hx,dis hv hx,dis hc hy,dis hu hy,dis hv hy,
      dis hc hz,dis hu hz,dis hv hz,dis hc hs,dis hu hs,dis hv hs,non xy,non yz,non (xy.trans yz),xs,ys,(non sz).symm]
  obtain ⟨e,mon⟩ := sorted_labeling T h (inj.mono (coe_subset.mpr sub)) size
  let P (i : Fin 7) := (e i).val
  have allV i : P i∈A∪B := sub (e i).property
  let I (a : Space 2) (ha : a∈T) := e.symm ⟨a,ha⟩
  have eq (a ha) : P (I a ha)=a := congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
  let C := I c (by simp [T])
  let U := I u (by simp [T])
  let V := I v (by simp [T])
  let X := I x (by simp [T])
  let Y := I y (by simp [T])
  let Z := I z (by simp [T])
  let S := I s (by simp [T])
  let σ i j k := tripleSign (P i) (P j) (P k)
  have same : extendSigns σ=σ := by
    let emb : Fin 7 ↪ ↥(A∪B) := ⟨fun i => ⟨P i,allV i⟩,fun a b eq =>
      e.injective (Subtype.ext (congrArg (fun v : ↥(A∪B) => v.val) eq))⟩
    funext i j k
    exact extendSigns_sound _ gp emb i j k
  have pack : SortedPacketConstraints σ := fun _ _ _ _ ab bc cd => projected_packet h (mon ab) (mon bc) (mon cd)
  have facts : TripleWedgeSigns σ C U V X Y Z S := by
    apply triple_wedge_realization gp no h.toAffineMap sep P allV
    all_goals simp only [C,U,V,X,Y,Z,S,eq,LinearMap.coe_toAffineMap]; assumption
  have lt {a b} {ha : a∈T} {hb : b∈T} (t : h a<h b) : I a ha<I b hb :=
    mon.lt_iff_lt.mp (by change h (P (I a ha))<h (P (I b hb)); rwa [eq,eq])
  have ne {a b} {ha : a∈T} {hb : b∈T} (t : a≠b) : I a ha≠I b hb :=
    fun v => t (by simpa only [eq] using congrArg P v)
  have xy' : X<Y := lt xy
  have yz' : Y<Z := lt yz
  have sz' : S<Z := lt sz
  have sx : S≠X := ne xs.symm
  have sy : S≠Y := ne ys.symm
  have cu : C≠U := ne abc.1
  have cv : C≠V := ne abc.2.1
  have uv : U≠V := ne abc.2.2
  have lower (i : Fin 7) (ix : i<X) (is_ : i<S) : i.val<3 := by omega
  have upper (i : Fin 7) (ci : C < i) (ui : U < i) (vi : V < i) : 3 ≤ i.val := by omega
  have extFacts : TripleWedgeSigns (extendSigns σ) C U V X Y Z S := by rwa [same]
  have t := triple_wedge_triangle_signs σ pack extFacts
    (lower C (lt (sep c hc x hx)) (lt (sep c hc s hs))) (lower U (lt (sep u hu x hx)) (lt (sep u hu s hs)))
    (lower V (lt (sep v hv x hx)) (lt (sep v hv s hs))) cu cv uv
    (upper X (lt (sep c hc x hx)) (lt (sep u hu x hx)) (lt (sep v hv x hx)))
    (upper S (lt (sep c hc s hs)) (lt (sep u hu s hs)) (lt (sep v hv s hs))) xy' yz' sz' sx sy
  rw [same] at t
  simp only [InEitherTriangle,InTriangleCertificate,σ,X,Y,Z,S,eq,tripleSign,decide_eq_true_eq] at t
  rcases t with ⟨o,h₁,h₂,h₃⟩|⟨o,h₁,h₂,h₃⟩
  · exact (mem_triangle_iff_sides o).mpr ⟨h₁.le,h₂.le,h₃.le⟩
  · rw [reverse_three x z s]
    exact (mem_triangle_iff_sides o).mpr ⟨h₁.le,h₂.le,h₃.le⟩

/-- Claim 22.4: the first three points in any adjacent wedge containing
at least three B points are the three leftmost points of B. -/
theorem three_leftmost_in_wedge {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (no : ¬(dividedHoles A B).Nonempty) (h : Space 2 →ₗ[ℝ] ℝ)
    (inj : Set.InjOn h ((A∪B : Finset _):Set _)) (sep : ∀a∈A,∀b∈B,h a<h b)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (two : (outerIn B A).card=2) (size : 5≤B.card)
    {c u v x y z : Space 2} (hc : c∈A) (hu : u∈A) (hv : v∈A) (hx : x∈B) (hy : y∈B) (hz : z∈B)
    (ori : 0<planarOrientation c u v) (wx : x∈planarWedge c u v) (wy : y∈planarWedge c u v)
    (wz : z∈planarWedge c u v) (xy : h x<h y) (yz : h y<h z)
    (adj : ∀a∈A,a∈planarWedge c u v → a=c ∨ a=u ∨ a=v)
    (first : ∀b∈B,b∈planarWedge c u v → h b≤h z → b=x ∨ b=y ∨ b=z) :
    ∀s∈B,s∉({x,y,z}:Finset _) → h z<h s := by
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun a aa ab => (sep a aa a ab).false)
  have least (b) (bB : b∈B) (bw : b∈planarWedge c u v) : h x≤h b := by
    rcases le_or_gt (h b) (h z) with low|high
    · rcases first b bB bw low with rfl|rfl|rfl <;> first | exact le_rfl | exact xy.le | exact (xy.trans yz).le
    · exact (xy.trans (yz.trans high)).le
  have triangle := (wedge_triangle_of_no_pentagon gp no h.toAffineMap sep hc hu hv hx hy ori adj wx wy least xy).1
  have inner : x∉outerIn B A := by
    intro out
    have diff (a) (aA : a∈A) : a≠x := fun eq => Finset.disjoint_left.mp dis aA (eq.symm ▸ hx)
    have sub : ({u,y,v}:Set _)⊆((B∪A).erase x:Set _) := by
      intro p hp
      rcases hp with e|e|e <;> rw [e]
      · exact mem_erase.mpr ⟨diff u hu,mem_union_right _ hu⟩
      · exact mem_erase.mpr ⟨fun eq => xy.ne (congrArg h eq.symm),mem_union_left _ hy⟩
      · exact mem_erase.mpr ⟨diff v hv,mem_union_right _ hv⟩
    exact (extreme_iff_not_in_erase (mem_union_left A hx)).mp (mem_filter.mp out).2 (convexHull_mono sub triangle)
  apply triple_wedge_first h (inj.mono (coe_subset.mpr subset_union_right)) sep dis crit na two size hx hy hz xy yz inner
  intro s hs out sz
  apply earlier_outsider_triangle gp no h inj sep hc hu hv hx hy hz hs ori wx wy wz _ xy yz sz adj first
  intro sw
  have e := first s hs sw sz.le
  exact out (by simpa only [mem_insert,mem_singleton] using e)

/-- Set form of Claim 22.4, giving exactly the initial segment used to
truncate the four-wedge window in Claim 22.5. -/
theorem heavy_wedge_first_three {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (no : ¬(dividedHoles A B).Nonempty) (h : Space 2 →ₗ[ℝ] ℝ)
    (inj : Set.InjOn h ((A∪B : Finset _):Set _)) (sep : ∀a∈A,∀b∈B,h a<h b)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (two : (outerIn B A).card=2) (size : 5≤B.card)
    {c u v : Space 2} (hc : c∈A) (hu : u∈A) (hv : v∈A) (ori : 0<planarOrientation c u v)
    (adj : ∀a∈A,a∈planarWedge c u v → a=c ∨ a=u ∨ a=v)
    (many : 3≤(B.filter (·∈planarWedge c u v)).card) :
    ∃T : Finset (Space 2),T⊆B ∧ T.card=3 ∧ (∀p∈T,p∈planarWedge c u v) ∧
      ∀p∈T,∀q∈B,q∉T → h p<h q := by
  let W := B.filter (·∈planarWedge c u v)
  have room : 3≤W.card := many
  have sub : W⊆A∪B := (filter_subset ..).trans subset_union_right
  obtain ⟨e,mon⟩ := sorted_labeling W h (inj.mono (coe_subset.mpr sub)) rfl
  let i : Fin W.card := ⟨0,by omega⟩
  let j : Fin W.card := ⟨1,by omega⟩
  let k : Fin W.card := ⟨2,by omega⟩
  let P (t : Fin W.card) := (e t).val
  have mem t : P t∈B ∧ P t∈planarWedge c u v := mem_filter.mp (e t).property
  have xy : h (P i)<h (P j) := mon (show i<j by exact Nat.zero_lt_succ 0)
  have yz : h (P j)<h (P k) := mon (show j<k by exact Nat.lt_succ_self 1)
  have first (b) (hb : b∈B) (bw : b∈planarWedge c u v) (bound : h b≤h (P k)) :
      b=P i ∨ b=P j ∨ b=P k := by
    let t := e.symm ⟨b,mem_filter.mpr ⟨hb,bw⟩⟩
    have val : P t=b := congrArg Subtype.val (e.apply_symm_apply _)
    have low : t≤k := mon.le_iff_le.mp (by change h (P t)≤h (P k); rwa [val])
    have idx : t=i ∨ t=j ∨ t=k := by
      have l : t.val≤2 := low
      rcases (show t.val=0 ∨ t.val=1 ∨ t.val=2 by omega) with a|a|a
      · exact Or.inl (Fin.ext a)
      · exact Or.inr (Or.inl (Fin.ext a))
      · exact Or.inr (Or.inr (Fin.ext a))
    rcases idx with a|a|a <;> rw [←val,a] <;> simp
  have last := three_leftmost_in_wedge gp no h inj sep crit na two size hc hu hv
    (mem i).1 (mem j).1 (mem k).1 ori (mem i).2 (mem j).2 (mem k).2 xy yz adj first
  have diff {a b} (h₁ : h a<h b) : a≠b := fun e => h₁.ne (congrArg h e)
  refine ⟨{P i,P j,P k},insert_subset (mem i).1 (insert_subset (mem j).1 (singleton_subset_iff.mpr (mem k).1)),
    by simp [diff xy,diff yz,diff (xy.trans yz)],?_,?_⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> exact (mem _).2
  · intro p hp q hq out
    have zq := last q hq out
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> first | exact xy.trans (yz.trans zq) | exact yz.trans zq | exact zq

end
end ConvexHoles
