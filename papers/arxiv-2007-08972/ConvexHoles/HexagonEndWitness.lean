import ConvexHoles.HexagonEndSide
import ConvexHoles.HexagonRunEnd

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Two exclusive outer points of the first sector and one exclusive point
of the next sector. All premises concern points and half-planes in the
original configuration. -/
theorem exclusive_points_side {V A : Finset Pt} (gp : GeneralPosition V) (outer : ConvexPosition A)
    {d u v w p q x y t : Pt} (nd : [d,u,v,w,p,q,x,y,t].Nodup)
    (vertices : ∀z∈[d,u,v,w,p,q,x,y,t],z∈V ∧ z∈convexHull ℝ (A:Set Pt))
    (xa : x∈A) (ya : y∈A) (ta : t∈A)
    (uvw : 0<planarOrientation u v w) (duv : 0<planarOrientation d u v)
    (uvq : 0<planarOrientation u v q) (vwp : 0<planarOrientation v w p)
    (uvp : 0<planarOrientation u v p) (vdp : 0<planarOrientation v d p)
    (dvq : 0<planarOrientation d v q) (vwq : 0<planarOrientation v w q)
    (sx : x∈threeSector v p u) (sy : y∈threeSector v p u) (ox : x∉threeSector w q v)
    (st : t∈threeSector w q v) (ot : t∉threeSector v p u)
    (three : (A.filter (fun z => planarOrientation u v z<0)).card=3)
    (different : ∃z∈A,planarOrientation u v z<0 ∧ 0≤planarOrientation v w z) :
    0<planarOrientation v q x := by
  let L := [d,u,v,w,p,q,x,y,t]
  let toPoint (i : Fin 9) := L.get i
  have mem (i : Fin 9) : toPoint i∈V ∧ toPoint i∈convexHull ℝ (A:Set Pt) :=
    vertices _ (List.get_mem ..)
  let P : Fin 9 ↪ ↥V := ⟨fun i => ⟨toPoint i,(mem i).1⟩,fun a b eq =>
    nd.get_inj_iff.mp (congrArg (fun z : ↥V => z.val) eq)⟩
  have sec (a b c i : Fin 9) : SectorSigns (RealSigns P) a b c i ↔
      toPoint i∈threeSector (toPoint a) (toPoint b) (toPoint c) := by
    simp [P,RealSigns,SectorSigns,tripleSign,threeSector]
  apply of_decide_eq_true
  apply positive_end_side gp P outer (fun i => (mem i).2) xa ya ta
    ⟨decide_eq_true uvw,decide_eq_true duv,decide_eq_true uvq,decide_eq_true vwp⟩
    ⟨decide_eq_true uvp,decide_eq_true vdp,decide_eq_true dvq,decide_eq_true vwq⟩
    ⟨(sec 2 4 1 6).mpr sx,(sec 2 4 1 7).mpr sy⟩ (fun h => ox ((sec 3 5 2 6).mp h))
    ((sec 3 5 2 8).mpr st) (fun h => ot ((sec 2 4 1 8).mp h)) three different

end
end ConvexHoles.Hexagon
