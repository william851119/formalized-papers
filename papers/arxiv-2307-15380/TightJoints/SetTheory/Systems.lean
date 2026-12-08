import KKEntropy.PartialMain

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions CliquePowers Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {r : ℕ}

def dimension (k m : Fin r→ℕ) := ∑i,k i*m i

abbrev Slot (m : Fin r→ℕ) := (i : Fin r) × Fin (m i)

/-- Definitions 7.1 and 7.2. A selected flat must contain the joint represented
by P, which in the subset coordinates means that its label is a subset of P. -/
def JointSet (k m : Fin r→ℕ) (δ : ℕ) (F : Fin r→Finset (Finset V)) (P : Finset V) : Prop :=
  P.card=dimension k m+δ ∧ ∃E : Slot m→Finset V,
    (∀a,E a∈F a.1 ∧ E a⊆P ∧ (P\E a).card=k a.1) ∧
    Pairwise (fun a b => Disjoint (P\E a) (P\E b))

def JointSystem (k m : Fin r→ℕ) (δ : ℕ) (A : Finset (Finset V))
    (F : Fin r→Finset (Finset V)) : Prop :=
  (∀i,∀E∈F i,E.card=dimension k m+δ-k i) ∧ ∀P∈A,JointSet k m δ F P

/-- In the unprojected case the disjoint blocks of Definition 7.2 cover P,
as stipulated in Definition 7.1. -/
theorem partition_zero (k m : Fin r→ℕ) {P : Finset V} (size : P.card=dimension k m)
    (E : Slot m→Finset V) (cards : ∀a,(P\E a).card=k a.1)
    (dis : Pairwise (fun a b => Disjoint (P\E a) (P\E b))) :
    univ.biUnion (fun a => P\E a)=P := by
  apply eq_of_subset_of_card_le (biUnion_subset.mpr (fun _ _ => sdiff_subset))
  rw [card_biUnion (fun a _ b _ h => dis h),size]
  simp only [cards,dimension,Fintype.sum_sigma,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [Nat.mul_comm]

/-- Section 7.1's specialization to lines. Each complementary block is a
singleton, so the certificates are exactly d different contained facets. -/
theorem line_joint_iff {d δ : ℕ} (hd : 0<d) (H : Finset (Finset V)) (P : Finset V)
    (un : ∀ E∈H,E.card=d+δ-1) :
    JointSet (r:=1) (fun _ => 1) (fun _ => d) δ (fun _ => H) P ↔
    P.card=d+δ ∧ d≤(H.filter (fun E => E⊆P)).card := by
  simp only [JointSet,dimension,Fin.sum_univ_one,one_mul]
  constructor
  · rintro ⟨size,E,sel,dis⟩
    refine ⟨size,?_⟩
    let f (j : Fin d) : H.filter (fun E => E⊆P) :=
      ⟨E ⟨0,j⟩,mem_filter.mpr ⟨(sel _).1,(sel _).2.1⟩⟩
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      have dij := dis (i:=⟨0,i⟩) (j:=⟨0,j⟩) (by simpa)
      dsimp only at dij
      have same : E ⟨0,i⟩=E ⟨0,j⟩ := congrArg Subtype.val eq
      rw [same,disjoint_self] at dij
      have card := (sel (⟨0,j⟩ : Slot (fun _ : Fin 1 => d))).2.2
      simp [dij] at card
    simpa using Fintype.card_le_of_injective f inj
  · rintro ⟨size,large⟩
    obtain ⟨T,sub,tc⟩ := exists_subset_card_eq large
    let e : Fin d ≃ T := (Fintype.equivFinOfCardEq (show Fintype.card ↥T=d by simpa using tc)).symm
    let E (a : Slot (fun _ : Fin 1 => d)) := (e a.2).val
    have mem (a : Slot (fun _ : Fin 1 => d)) := mem_filter.mp (sub (e a.2).property)
    have sz (a : Slot (fun _ : Fin 1 => d)) : (P\E a).card=1 := by
      rw [card_sdiff_of_subset (mem a).2,size,un _ (mem a).1]; omega
    refine ⟨size,E,fun a => ⟨(mem a).1,(mem a).2,sz a⟩,?_⟩
    rintro ⟨i,a⟩ ⟨j,b⟩ ne
    obtain rfl : i=j := Subsingleton.elim _ _
    have ab : a≠b := fun h => ne (h ▸ rfl)
    obtain ⟨x,sx⟩ := card_eq_one.mp (sz ⟨i,a⟩)
    obtain ⟨y,sy⟩ := card_eq_one.mp (sz ⟨i,b⟩)
    rw [sx,sy,disjoint_singleton_left,mem_singleton]
    intro eq
    have same : E ⟨i,a⟩=E ⟨i,b⟩ := by
      have diff := sx.trans ((congrArg singleton eq).trans sy.symm)
      ext z
      have h := Finset.ext_iff.mp diff z
      have ma : z∈E ⟨i,a⟩ → z∈P := fun hz => (mem ⟨i,a⟩).2 hz
      have mb : z∈E ⟨i,b⟩ → z∈P := fun hz => (mem ⟨i,b⟩).2 hz
      simp only [mem_sdiff] at h
      exact ⟨fun za => by_contra (fun nb => (h.mpr ⟨ma za,nb⟩).2 za),
        fun zb => by_contra (fun na => (h.mp ⟨mb zb,na⟩).2 zb)⟩
    exact ab (e.injective (Subtype.ext same))

end
end TightJoints.SetTheory
