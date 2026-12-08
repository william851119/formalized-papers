import EvenDegeneracy.Stars.AdaptiveData

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Random UW Stars
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (D : Plan V)

omit [Fintype V] [LinearOrder V] in
private theorem exterior_iff {T : Finset (Pair V)} {x y : Pair V→Bit} :
    outside T x=outside T y ↔ ∀ e∉T,x e=y e :=
  ⟨fun h e a=>congrFun h ⟨e,a⟩,fun h=>funext fun e=>h e e.prop⟩

theorem historical_iff (hs : 0<s) (G H : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G))
    (op : Succeeds ((D.opposite.experiment hs).run G)) :
    D.historical hs G=D.historical hs H ↔
      outside (interior D.U D.W) (encode G)=outside (interior D.U D.W) (encode H) ∧
      Side.principalQueries (sideBits D.U (encode G))=Side.principalQueries (sideBits D.U (encode H)) ∧
      (D.sideRun s hs G ok).side.auxiliaryQueries (sideBits D.W (encode G))=
        (D.sideRun s hs G ok).side.auxiliaryQueries (sideBits D.W (encode H)) ∧
      Side.principalQueries (sideBits D.W (encode G))=Side.principalQueries (sideBits D.W (encode H)) ∧
      (D.opposite.sideRun s hs G op).side.auxiliaryQueries (sideBits D.U (encode G))=
        (D.opposite.sideRun s hs G op).side.auxiliaryQueries (sideBits D.U (encode H)) := by
  let t := (D.experiment hs).run G
  let u := (D.opposite.experiment hs).run G
  let S := interior D.U D.W
  have swap : interior D.opposite.U D.opposite.W=S := union_comm ..
  have dis := D.exposed_exterior hs G ok
  have dis' := D.opposite.exposed_exterior hs G op
  rw [swap] at dis'
  have raw : UW.rawInfo (t,u) (fun _=>Sᶜ)=Sᶜ := by
    ext e
    simp only [UW.rawInfo,mem_union,mem_compl]
    exact or_iff_right_of_imp (fun a h=>a.elim (fun b=>disjoint_left.mp dis b h) (fun b=>disjoint_left.mp dis' b h))
  unfold historical
  rw [UW.pairedObservation_iff]
  change (∀e∈UW.rawInfo (t,u) (fun _=>Sᶜ),encode G e=encode H e) ∧
    (∀R∈UW.rowInfo (t,u) (fun _=>∅),edgeParity G R=edgeParity H R) ↔ _
  rw [raw]
  simp only [UW.rowInfo,union_empty,mem_compl,←exterior_iff,forall_mem_union]
  apply and_congr_right
  intro out
  have rev : outside (interior D.opposite.U D.opposite.W) (encode G)=outside (interior D.opposite.U D.opposite.W) (encode H) := by
    rwa [swap]
  have l := D.row_agreement_iff hs G ok (encode G) (encode H) out
  have r := D.opposite.row_agreement_iff hs G op (encode G) (encode H) rev
  change ((∀z∈parityQueries t,Stars.parity (encode G) z=Stars.parity (encode H) z) ∧
    (∀z∈parityQueries u,Stars.parity (encode G) z=Stars.parity (encode H) z)) ↔ _
  exact (and_congr l r).trans and_assoc

theorem gamma_fixed_iff (hs : 0<s) (η : ℕ) (G H : SimpleGraph V)
    (ok : Succeeds ((D.experiment hs).run G)) (op : Succeeds ((D.opposite.experiment hs).run G)) :
    D.gamma hs η G=D.gamma hs η H ↔
      fixedInfo (D.opposite.sideRun s hs G op).side (D.sideRun s hs G ok).side η (encode G)=
      fixedInfo (D.opposite.sideRun s hs G op).side (D.sideRun s hs G ok).side η (encode H) := by
  rw [D.gamma_iff]
  unfold pairedRecord
  simp only [Prod.mk.injEq]
  have equiv := D.historical_iff hs G H ok op
  constructor
  · rintro ⟨h,l,r⟩
    obtain ⟨t,u⟩ := D.same_histories hs h
    rw [←t] at l
    rw [←u] at r
    have lb := (D.basePacket_iff hs G ok η _ _).mp l
    have rb := (D.opposite.basePacket_iff hs G op η _ _).mp r
    obtain ⟨out,a,b,c,d⟩ := equiv.mp h
    exact Prod.ext out (Prod.ext (Prod.ext rb (Prod.ext a d)) (Prod.ext lb (Prod.ext c b)))
  · intro fixed
    obtain ⟨out,info⟩ := Prod.mk.inj fixed
    obtain ⟨ri,li⟩ := Prod.mk.inj info
    obtain ⟨rb,rah⟩ := Prod.mk.inj ri
    obtain ⟨a,d⟩ := Prod.mk.inj rah
    obtain ⟨lb,lah⟩ := Prod.mk.inj li
    obtain ⟨c,b⟩ := Prod.mk.inj lah
    have h := equiv.mpr ⟨out,a,b,c,d⟩
    obtain ⟨t,u⟩ := D.same_histories hs h
    refine ⟨h,?_,?_⟩
    · rw [←t]; exact (D.basePacket_iff hs G ok η _ _).mpr lb
    · rw [←u]; exact (D.opposite.basePacket_iff hs G op η _ _).mpr rb

end
end EvenDegeneracy.OrderedBlocks.Plan
