import ConvexHoles.HexagonFanSupport
import ConvexHoles.HexagonEndWitness

namespace ConvexHoles.Hexagon.LayeredFan
open Finset
open scoped Classical
noncomputable section

/-- When the two points of the first sector are exclusive and the next
sector is nonempty, its apex and the first supporting edge enclose the
first apex. This is the first endpoint of the replacement in Lemma 2. -/
theorem first_end_with_apexes {b c : ℕ} [NeZero b] [NeZero c] {V U A : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (shell : U=Valtr.extra V A) (av : A⊆V) (outer : ConvexPosition A) (non : A.Nonempty)
    (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
      (Valtr.extra V A).card≤(Valtr.extra V Z).card) (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    (i : Fin b) {p q : Pt} (sp : IsFanApex V U B d i p)
    (sq : IsFanApex V U B d (successor i) q) (pq : p≠q)
    (two : (A.filter (·∈threeSector (B (successor i)) p (B i))).card=2)
    (dis : Disjoint (A.filter (·∈threeSector (B (successor i)) p (B i)))
      (A.filter (·∈threeSector (B (successor (successor i))) q (B (successor i)))))
    (next : (A.filter (·∈threeSector (B (successor (successor i))) q (B (successor i)))).Nonempty) :
    p∈convexHull ℝ ({B i,B (successor i),q}:Set Pt) := by
  let j := successor i
  let k := successor j
  let u := B i
  let v := B j
  let w := B k
  let S := A.filter (·∈threeSector v p u)
  let T := A.filter (·∈threeSector w q v)
  change S.card=2 at two
  change Disjoint S T at dis
  change T.Nonempty at next
  obtain ⟨t,ht⟩ := next
  obtain ⟨x,y,xy,pair⟩ := card_eq_two.mp two
  have xs : x∈S := pair ▸ mem_insert_self ..
  have ys : y∈S := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  have htA := (mem_filter.mp ht).1
  have uU (l : Fin b) : B l∈U := (mem_filter.mp (h.outer l)).1
  have pc := (mem_filter.mp sp.1).1
  have qc := (mem_filter.mp sq.1).1
  have pU := (mem_sdiff.mp pc).1
  have qU := (mem_sdiff.mp qc).1
  have dU := (mem_sdiff.mp h.center_core).1
  have side := h.apex_signs i sp
  have side' := h.apex_signs j sq
  have uvp : 0<planarOrientation u v p := side.2.1
  have uvq : 0<planarOrientation u v q := h.outer_pos i qc
  have vwp : 0<planarOrientation v w p := h.outer_pos j pc
  have vwq : 0<planarOrientation v w q := side'.2.1
  have vdp : 0<planarOrientation v d p := side.2.2
  have dvq : 0<planarOrientation d v q := side'.1
  have vqd := orientation_cyclic d v q ▸ dvq
  have vwd : 0<planarOrientation v w d := h.outer_pos j h.center_core
  have vqp : 0<planarOrientation v q p := by
    have eq : planarOrientation v w d*planarOrientation v q p =
        planarOrientation v q d*planarOrientation v w p+planarOrientation v w q*planarOrientation v d p := by
      unfold planarOrientation; ring
    exact pos_of_mul_pos_right (eq ▸ add_pos (mul_pos vqd vwp) (mul_pos vwq vdp)) vwd.le
  apply (mem_triangle_iff_sides uvq).mpr
  refine ⟨uvp.le,vqp.le,?_⟩
  by_contra! bad
  have uqp : 0<planarOrientation u q p := by
    rw [orientation_cyclic q u p,orientation_swap] at bad
    exact neg_neg_iff_pos.mp bad
  have size := le_trans (by decide : 2≤3) h.bs
  have ij : i≠j := (successor_ne size i).symm
  have ik : i≠k := (twice_ne h.bs i).symm
  have jk : j≠k := (successor_ne size j).symm
  have uvw : 0<planarOrientation u v w := edge_orientation size h.bt i k ik.symm jk.symm
  have duv := (orientation_cyclic d u v).symm ▸ h.outer_pos i h.center_core
  have inside {z} (zu : z∈U) := (Valtr.extra_mem.mp (shell ▸ zu)).2.1
  have one := h.support_triple shell av outer minimal noHex i
  have diff := successive_supports_differ h.gp av outer non minimal uvw (by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact shell ▸ uU i
    rcases mem_insert.mp hz with rfl|hz
    · exact shell ▸ uU j
    · exact mem_singleton.mp hz ▸ shell ▸ uU k) one (h.support_triple shell av outer minimal noHex j)
  have orig {a b' : Pt} (aU : a∈U) (ba : b'∈A) : a≠b' :=
    fun eq => (Valtr.extra_mem.mp (shell ▸ aU)).2.2 (eq ▸ ba)
  have points (a b' : Pt) (ha : a∈S) (hb : b'∈S) (ab : a≠b') : 0<planarOrientation v q a := by
    have aa := (mem_filter.mp ha).1
    have ba := (mem_filter.mp hb).1
    have ltA : ∀z∈[a,b',t],z∈A := by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz; rcases hz with rfl|rfl|rfl <;> assumption
    have ltU : ∀z∈[d,u,v,w,p,q],z∈U := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
      exacts [dU,uU i,uU j,uU k,pU,qU]
    have ndIn : [d,u,v,w,p,q].Nodup := by
      have dp : d≠p := fun e => (mem_sdiff.mp h.dc).2 (e ▸ sp.1)
      have dq : d≠q := fun e => (mem_sdiff.mp h.dc).2 (e ▸ sq.1)
      have bp (l : Fin b) : B l≠p := fun e => (mem_sdiff.mp pc).2 (e ▸ h.outer l)
      have bq (l : Fin b) : B l≠q := fun e => (mem_sdiff.mp qc).2 (e ▸ h.outer l)
      simp [u,v,w,h.center_ne_outer,dp,dq,ij,ik,jk,bp,bq,pq]
    have at' : a≠t := fun e => Finset.disjoint_left.mp dis ha (e ▸ ht)
    have bt' : b'≠t := fun e => Finset.disjoint_left.mp dis hb (e ▸ ht)
    have ndOut : [a,b',t].Nodup := by simp [ab,at',bt']
    have nd : ([d,u,v,w,p,q]++[a,b',t]).Nodup := List.nodup_append.mpr
      ⟨ndIn,ndOut,fun z hz z' hz' => orig (ltU z hz) (ltA z' hz')⟩
    have vertices : ∀z∈[d,u,v,w,p,q]++[a,b',t],z∈V ∧ z∈convexHull ℝ (A:Set Pt) := by
      intro z hz
      rcases List.mem_append.mp hz with left|right
      · exact ⟨h.island.1 (ltU _ left),inside (ltU _ left)⟩
      · exact ⟨av (ltA _ right),subset_convexHull ℝ _ (ltA _ right)⟩
    exact exclusive_points_side h.gp outer nd vertices aa ba htA uvw duv uvq vwp uvp vdp dvq vwq
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun inc => Finset.disjoint_left.mp dis ha (mem_filter.mpr ⟨aa,inc⟩))
      (mem_filter.mp ht).2 (fun inc => Finset.disjoint_left.mp dis (mem_filter.mpr ⟨htA,inc⟩) ht) one diff
  have perm : ({v,p,u}:Finset Pt)={u,v,p} := by ext z; simp; tauto
  obtain ⟨H,num,genuine⟩ := convex_end_hexagon h.gp av outer (h.island.1 qU) uvp uvq uqp vqp
    (perm ▸ sp.2.2) (by
      intro z hz
      rcases hz with (rfl|rfl|rfl|eq)
      exacts [inside (uU j),inside pU,inside (uU i),Set.mem_singleton_iff.mp eq ▸ inside qU])
    (fun _ hz => h.support_side i (shell.symm ▸ hz)) (Finset.Subset.refl S) two (by
      intro a ha
      obtain rfl|rfl : a=x ∨ a=y := by simpa [pair] using ha
      exacts [points _ _ xs ys xy,points _ _ ys xs xy.symm])
  exact noHex H num genuine

end
end ConvexHoles.Hexagon.LayeredFan
