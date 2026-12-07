import ConvexHoles.ReflexCoordinates
import ConvexHoles.ReflexReplacement

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Two strict affine half-plane constraints on a point force it into one
fixed side of the missing cone. The choice depends only on four values at
the two boundary vertices. -/
private theorem signs_of_two_heights {r s U V P Q : ℝ}
    (u : 0<U) (v : 0<V) (p : 0<P) (l : r*U+s*V<0) (f : 0<r*P+s*Q) :
    (0<U*Q-P*V → r<0) ∧ (U*Q-P*V≤0 → s<0) := by
  have positive : 0<s*(U*Q-P*V) := by nlinarith only [mul_pos u f,mul_neg_of_pos_of_neg p l]
  rcases mul_pos_iff.mp positive with ⟨sp,dp⟩|⟨sn,dn⟩
  · refine ⟨fun _=>lt_of_not_ge (fun rn=>?_),fun dn=>(dp.not_ge dn).elim⟩
    exact l.not_ge (add_nonneg (mul_nonneg rn u.le) (mul_nonneg sp.le v.le))
  · exact ⟨fun dp=>(dp.not_ge dn.le).elim,fun _=>sn⟩

/-- The reflex case of Lemma 8 when both bounding left points precede
the apex. The retained nonboundary points lie to its right. -/
theorem reflex_left_transfer {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    {c u v : Space 2} (ca : c∈A) (ua : u∈A) (va : v∈A) (cu : c≠u) (cv : c≠v) (uv : u≠v)
    (L : Space 2 →ᵃ[ℝ] ℝ) (sep : ∀x∈A,∀y∈B,L x<L y) (ul : L u<L c) (vl : L v<L c)
    (forward : ∀x∈A,x∈reflexWedge c u v → x≠c → x≠u → x≠v → L c<L x) :
    (dividedHoles (A.filter (·∈reflexWedge c u v)) (B.filter (·∈reflexWedge c u v))).Nonempty →
    (dividedHoles A B).Nonempty := by
  let W := reflexWedge c u v
  let Z := A∪B
  obtain ⟨K⟩ := reflex_coordinates gp (mem_union_left B ca) (mem_union_left B ua) (mem_union_left B va) cu cv uv
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have right_in {x} (hx : L c≤L x) : x∈W := by
    apply (K.wide x).mpr
    by_contra! pos
    have l := K.eval L x
    nlinarith only [hx,l,mul_neg_of_pos_of_neg pos.1 (sub_neg.mpr ul),mul_neg_of_pos_of_neg pos.2 (sub_neg.mpr vl)]
  have bIn (x) (xb : x∈B) : x∈W := right_in (sep c ca x xb).le
  rintro ⟨H,localH⟩
  obtain ⟨_,hole⟩ := mem_holes.mp (mem_filter.mp localH).1
  have un : (A.filter (·∈W))∪(B.filter (·∈W))=Z.filter (·∈W) := by simp [Z,filter_union]
  change IsHole ((A.filter (·∈W))∪(B.filter (·∈W))) H at hole
  rw [un] at hole
  have hw (x) (xh : x∈H) := (mem_filter.mp (hole.1 xh)).2
  have pos (x) (xh : x∈H) (xc : x≠c) (xu : x≠u) (xv : x≠v) : L c<L x :=
    (mem_union.mp (mem_filter.mp (hole.1 xh)).1).elim
      (fun xa=>forward x xa (hw x xh) xc xu xv) (fun xb=>sep c ca x xb)
  have lift {x} (xh : x∈H) (xa : x∈A) (stay : convexHull ℝ ((H.erase x : Finset _) : Set _) ⊆ W) :=
    reflex_apex_replacement gp W localH xh xa dis stay (fun _ z zb _=>bIn z zb)
  have easy {x} (xh : x∈H) (xa : x∈A)
      (allowed : ∀ y∈H,y≠x → y≠u ∧ y≠v) : (dividedHoles A B).Nonempty := by
    apply lift xh xa
    intro p hp
    apply right_in
    have sub : (↑(H.erase x) : Set _) ⊆ L ⁻¹' Set.Ici (L c) := by
      intro y hy
      obtain ⟨ne,m⟩ := mem_erase.mp hy
      by_cases yc : y=c
      · change L c≤L y
        exact (congrArg L yc).ge
      obtain ⟨a,b⟩ := allowed y m ne
      exact (pos y m yc a b).le
    exact convexHull_min sub (Convex.affine_preimage L (convex_Ici _)) hp
  by_cases unH : u∈H
  · by_cases vnH : v∈H
    · have cw : c∈W := (K.wide c).mpr (Or.inl K.αc.le)
      obtain ⟨f,support⟩ := angular_support (generalPosition_subset gp (filter_subset ..)) hole
        (mem_filter.mpr ⟨mem_union_left B ca,cw⟩)
      let U := L c-L u
      let V := L c-L v
      let P := f u-f c
      let Q := f v-f c
      have uP : 0<U := sub_pos.mpr ul
      have vP : 0<V := sub_pos.mpr vl
      have pP : 0<P := sub_pos.mpr (support u unH cu.symm)
      have signs (y) (yh : y∈H) (yc : y≠c) (yu : y≠u) (yv : y≠v) :
          (0<U*Q-P*V → K.α y<0) ∧ (U*Q-P*V≤0 → K.β y<0) := by
        apply signs_of_two_heights uP vP pP
        · dsimp [U,V]
          nlinarith only [K.eval L y,pos y yh yc yu yv]
        · dsimp [P,Q]
          nlinarith only [K.eval f y,support y yh yc]
      by_cases d : 0<U*Q-P*V
      · apply lift unH ua
        have sub : (↑(H.erase u) : Set _) ⊆ K.α ⁻¹' Set.Iic 0 := by
          intro y hy
          obtain ⟨yu,yh⟩ := mem_erase.mp hy
          by_cases yc : y=c
          · exact yc ▸ K.αc.le
          by_cases yv : y=v
          · exact yv ▸ K.αv.le
          exact ((signs y yh yc yu yv).1 d).le
        intro p hp
        exact (K.wide p).mpr (.inl (convexHull_min sub (Convex.affine_preimage _ (convex_Iic _)) hp))
      · apply lift vnH va
        have sub : (↑(H.erase v) : Set _) ⊆ K.β ⁻¹' Set.Iic 0 := by
          intro y hy
          obtain ⟨yv,yh⟩ := mem_erase.mp hy
          by_cases yc : y=c
          · exact yc ▸ K.βc.le
          by_cases yu : y=u
          · exact yu ▸ K.βu.le
          exact ((signs y yh yc yu yv).2 (le_of_not_gt d)).le
        intro p hp
        exact (K.wide p).mpr (.inr (convexHull_min sub (Convex.affine_preimage _ (convex_Iic _)) hp))
    · exact easy unH ua (fun y yh yu=>⟨yu,fun eq=>vnH (eq ▸ yh)⟩)
  · by_cases vnH : v∈H
    · exact easy vnH va (fun y yh yv=>⟨fun eq=>unH (eq ▸ yh),yv⟩)
    · obtain ⟨a,am⟩ := (mem_filter.mp localH).2.1
      exact easy (mem_inter.mp am).1 (mem_filter.mp (mem_inter.mp am).2).1
        (fun y yh _=>⟨fun e=>unH (e ▸ yh),fun e=>vnH (e ▸ yh)⟩)

end
end ConvexHoles
