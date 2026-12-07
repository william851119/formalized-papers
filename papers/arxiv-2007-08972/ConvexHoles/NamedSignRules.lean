import ConvexHoles.SignatureClauseRules

namespace ConvexHoles
open Finset SignatureLiteral
open scoped Classical
noncomputable section

/-- A fixed list of named geometric points. Their numerical labels may
come in any order relative to their distinct horizontal coordinates. -/
structure NamedPlane (n : ℕ) where
  ambient : Finset (Space 2)
  gp : GeneralPosition ambient
  label : Fin n ↪ ↥ambient
  horizontal : Function.Injective (fun i => (label i).val 0)
  marked : ℕ → ℕ → ℕ → Prop := fun _ _ _ => False

namespace NamedPlane
variable {n : ℕ} [NeZero n] (P : NamedPlane n)

def point (a : ℕ) : Space 2 := (P.label (Fin.ofNat n a)).val

@[simp] theorem point_val (a : Fin n) : P.point a.val=(P.label a).val := by
  unfold point
  congr 2
  apply Fin.ext
  simp [Fin.ofNat,a.isLt,Nat.mod_eq_of_lt]

/-- Existing sign and polygon atoms retain their geometry. A pair of
horizontal coordinates is stored separately from the orientation atoms. -/
def eval : SignatureAtom → Prop
  | .sign a b c => tripleSign (P.point a) (P.point b) (P.point c)=true
  | .triangle a b _ _ => P.point a 0<P.point b 0
  | .inside w p => ∀i : Fin 5,tripleSign (P.point (w.get i)) (P.point (w.get (i+1))) (P.point p)=true
  | .cone a b c => P.marked a b c
  | _ => False

def before (a b : ℕ) : SignatureLiteral := if a=b then ⟨.zero,true⟩ else
  if a<b then ⟨.triangle a b 0 0,true⟩ else ⟨.triangle b a 0 0,false⟩

theorem holds_before {a b : ℕ} (ha : a<n) (hb : b<n) :
    (before a b).Holds P.eval ↔ P.point a 0<P.point b 0 := by
  unfold before
  split
  · rename_i eq
    subst b
    simp [Holds,eval]
  split
  · rfl
  · rename_i high
    change (¬P.point b 0<P.point a 0) ↔ P.point a 0<P.point b 0
    have ne : P.point a 0≠P.point b 0 := by
      intro eq
      have e : (⟨a,ha⟩ : Fin n)=⟨b,hb⟩ := P.horizontal (by simpa only [←P.point_val] using eq)
      exact (by assumption : a≠b) (congrArg Fin.val e)
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) ne,fun h => not_lt.mpr h.le⟩

theorem holds_turn {a b c : ℕ} (ha : a<n) (hb : b<n) (hc : c<n) :
    (directed a b c).Holds P.eval ↔ tripleSign (P.point a) (P.point b) (P.point c)=true := by
  let raw (a b c : ℕ) := tripleSign (P.point a) (P.point b) (P.point c)
  have parity : (directed a b c).Holds P.eval ↔ extendSigns raw a b c=true := by
    unfold directed extendSigns
    split_ifs <;> simp [raw,Holds,eval]
  rw [parity]
  let i : Fin n := ⟨a,ha⟩
  let j : Fin n := ⟨b,hb⟩
  let k : Fin n := ⟨c,hc⟩
  have geom := extendSigns_sound P.ambient P.gp P.label i j k
  change extendSigns raw i.val j.val k.val=true ↔ tripleSign (P.point i.val) (P.point j.val) (P.point k.val)=true
  simpa only [extendSigns,raw,Fin.val_inj,←Fin.lt_def,P.point_val] using congrArg (·=true) geom |>.to_iff

end NamedPlane
end
end ConvexHoles
