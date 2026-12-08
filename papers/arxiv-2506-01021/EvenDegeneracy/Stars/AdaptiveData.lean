import EvenDegeneracy.Stars.PairedGraph
import EvenDegeneracy.UWPairedAtom
import EvenDegeneracy.SideTranscript

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Random UW Stars
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (D : Plan V)

def opposite : Plan V := ⟨D.A,D.W,D.U,D.aw,D.au,D.uw.symm⟩



def supports (hs : 0<s) (tr : List (Round V)) :=
  ∃G : SimpleGraph V, (D.experiment hs).run G=tr ∧ Succeeds tr

/-- The side constructed from a successful transcript depends on its helper
list and the fixed blocks alone. The witness in supports verifies its fields. -/
def recordedSide (hs : 0<s) (tr : List (Round V)) (valid : D.supports hs tr) :
    Stars.Side (↥D.W) s (helpers tr).length where
  block := label D.W s
  bound := label_bound D.W s
  reverse := label_reverse D.W s
  removed := ⟨fun j=>⟨(helpers tr).get j,by
    obtain ⟨G,rfl,ok⟩ := valid
    exact ((D.sideRun s hs G ok).side.removed j).prop⟩,by
    obtain ⟨G,rfl,ok⟩ := valid
    exact (D.sideRun s hs G ok).side.removed.injective⟩
  cyclic := by
    obtain ⟨G,rfl,ok⟩ := valid
    exact (D.sideRun s hs G ok).side.cyclic

def valueClass {X Y : Type*} [Fintype X] (f : X→Y) (x : X) : Finset X :=
  univ.filter (fun a=>f a=f x)

theorem recordedSide_eq (hs : 0<s) (G : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G))
    (valid : D.supports hs ((D.experiment hs).run G)) :
    D.recordedSide hs ((D.experiment hs).run G) valid=(D.sideRun s hs G ok).side := rfl

def basePacket (hs : 0<s) (tr : List (Round V)) (η : ℕ) (x : Pair V→Bit) : Finset (Pair D.W→Bit) :=
  if h : D.supports hs tr then
    let S := D.recordedSide hs tr h
    valueClass (S.baseInfo η) (sideBits D.W x)
  else ∅

private theorem class_eq {X Y : Type*} [Fintype X] (f : X→Y) (x y : X) :
    valueClass f x=valueClass f y ↔ f x=f y := by
  unfold valueClass
  constructor
  · intro h
    have hx : x∈univ.filter (fun a=>f a=f x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rw [h] at hx
    exact (mem_filter.mp hx).2
  · intro h; rw [h]

theorem basePacket_iff (hs : 0<s) (G : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G))
    (η : ℕ) (x y : Pair V→Bit) :
    D.basePacket hs ((D.experiment hs).run G) η x=D.basePacket hs ((D.experiment hs).run G) η y ↔
      (D.sideRun s hs G ok).side.baseInfo η (sideBits D.W x)=(D.sideRun s hs G ok).side.baseInfo η (sideBits D.W y) := by
  have valid : D.supports hs ((D.experiment hs).run G) := ⟨G,rfl,ok⟩
  simp only [basePacket,dif_pos valid,class_eq,D.recordedSide_eq hs G ok]
  exact Iff.rfl

def historical (hs : 0<s) (G : SimpleGraph V) :=
  UW.pairedObservation (D.experiment hs) (D.opposite.experiment hs)
    (fun _=>(interior D.U D.W)ᶜ) (fun _=>∅) G

/-- Definition 5.3. The historical queries and exterior edges are recorded
first. Each base packet records the remaining side-specific edge and parity
information by its fiber among all assignments of that side. -/
def pairedRecord (hs : 0<s) (η : ℕ) (G : SimpleGraph V) :=
  (D.historical hs G,
    D.basePacket hs ((D.experiment hs).run G) η (encode G),
    D.opposite.basePacket hs ((D.opposite.experiment hs).run G) η (encode G))

/-- A finite-valued representation of the paired record for averaging. -/
def gamma (hs : 0<s) (η : ℕ) (G : SimpleGraph V) : Finset (SimpleGraph V) :=
  valueClass (D.pairedRecord hs η) G

theorem gamma_iff (hs : 0<s) (η : ℕ) (G H : SimpleGraph V) :
    D.gamma hs η G=D.gamma hs η H ↔ D.pairedRecord hs η G=D.pairedRecord hs η H :=
  class_eq (D.pairedRecord hs η) G H

theorem same_histories (hs : 0<s) {G H : SimpleGraph V} (eq : D.historical hs G=D.historical hs H) :
    (D.experiment hs).run G=(D.experiment hs).run H ∧
    (D.opposite.experiment hs).run G=(D.opposite.experiment hs).run H :=
  Prod.mk.inj (congrArg Prod.fst eq)

end
end EvenDegeneracy.OrderedBlocks.Plan
