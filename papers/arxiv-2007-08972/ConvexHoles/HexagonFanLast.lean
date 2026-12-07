import ConvexHoles.HexagonFanEnd
import ConvexHoles.HexagonReflectedApex

namespace ConvexHoles.Hexagon.LayeredFan
open Finset
open scoped Classical
noncomputable section

/-- The final apex lies inside the triangle formed by its supporting edge
and the penultimate apex, when the two end sectors of a tight run are disjoint. -/
theorem last_end_triangle {b c : ℕ} [NeZero b] [NeZero c] {V U A : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (shell : U=Valtr.extra V A) (av : A⊆V) (outer : ConvexPosition A) (non : A.Nonempty)
    (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
      (Valtr.extra V A).card≤(Valtr.extra V Z).card) (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    (i : Fin b) {p q : Pt} (first : fanApex V U B d i=some p)
    (second : fanApex V U B d (successor i)=some q)
    (two : (outerSector V A U B d (successor i)).card=2)
    (dis : Disjoint (outerSector V A U B d i) (outerSector V A U B d (successor i)))
    (prior : (outerSector V A U B d i).Nonempty) :
    q∈convexHull ℝ ({B (successor i),B (successor (successor i)),p}:Set Pt) := by
  let j := successor i
  let k := successor j
  let S := outerSector V A U B d i
  let T := outerSector V A U B d j
  have kj : successor k.rev=j.rev := successor_rev j
  have ji : successor j.rev=i.rev := successor_rev i
  have pq : p≠q := fun e => (successor_ne (le_trans (by decide : 2≤3) h.bs) i).symm
    (distinct_fan_apexes h.gp h.island h.bi h.bt h.bs h.dc first (e.symm ▸ second))
  have head : (reflected A).filter (·∈threeSector (mirroredList B (successor k.rev)) (mirror q) (mirroredList B k.rev))=reflected T := by
    change fanApex V U B d j=some q at second
    rw [kj]
    simpa only [mirroredList,Function.Embedding.coeFn_mk,Fin.rev_rev,T,outerSector,second] using
      mirrored_sector A (B k) q (B j)
  have tail : (reflected A).filter (·∈threeSector (mirroredList B (successor (successor k.rev))) (mirror p)
      (mirroredList B (successor k.rev)))=reflected S := by
    rw [kj,ji]
    simpa only [mirroredList,Function.Embedding.coeFn_mk,Fin.rev_rev,S,outerSector,first] using
      mirrored_sector A (B j) p (B i)
  have reverseDis : Disjoint (reflected T) (reflected S) := by
    apply Finset.disjoint_left.mpr
    intro x
    obtain ⟨y,rfl⟩ := mirror.surjective x
    exact fun yt ys => Finset.disjoint_left.mp dis (mem_reflected.mp ys) (mem_reflected.mp yt)
  have earlier : (reflected S).Nonempty := prior.image mirror
  have endPoint := (reflected_fan h).first_end_with_apexes (A:=reflected A) (by rw [shell,reflected_extra])
    (reflected_subset av) ((convexPosition_linear_image_iff mirror A).mpr outer) (non.image mirror)
    (reflected_minimal minimal) (reflected_no_hex noHex) k.rev (mirrored_apex (fanApex_spec second))
    (kj.symm ▸ mirrored_apex (fanApex_spec first)) (mirror.injective.ne pq.symm)
    (by rw [head,card_reflected]; exact two) (by rw [head,tail]; exact reverseDis)
    (by rw [tail]; exact earlier)
  rw [kj] at endPoint
  apply mirrored_triangle.mp
  simpa only [mirroredList,Function.Embedding.coeFn_mk,Fin.rev_rev] using endPoint

end
end ConvexHoles.Hexagon.LayeredFan
