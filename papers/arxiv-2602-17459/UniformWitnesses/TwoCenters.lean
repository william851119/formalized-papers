import UniformWitnesses.Construction

namespace UniformWitnesses.Construction
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In §3.1, Z is the part of the tail from position 3 through m. -/
def twoOwner (z w : V) (Z : Finset V) (s : ℕ) (A : Finset V) :=
  if s≤(A∩Z).card then z else w

def twoFamily (z w : V) (Z : Finset V) (d s : ℕ) :=
  family {z,w} (twoOwner z w Z s) d

omit [Fintype V] in
theorem two_owner_mem (z w : V) (Z : Finset V) (s : ℕ) (A : Finset V) :
    twoOwner z w Z s A∈({z,w}:Finset V) := by
  unfold twoOwner
  split <;> simp

omit [Fintype V] in
theorem missing_by_centers {F : Finset (Finset V)} {X K B : Finset V} (sub : B⊆X\K)
    (miss : ∀ Y∈F, (∀ i∈K, i∈X → i∉Y) → B⊆Y → False) : Missing F X B := by
  refine ⟨sub.trans sdiff_subset,fun Y hY eq => ?_⟩
  apply miss Y hY
  · intro i hiK hiX hiY
    have hiB := eq ▸ (mem_inter.mpr ⟨hiX,hiY⟩ : i∈X∩Y)
    exact (mem_sdiff.mp (sub hiB)).2 hiK
  · rw [←eq]
    exact inter_subset_right

theorem two_witness (z w : V) (zw : z≠w) (Z : Finset V) {d s : ℕ}
    (half : d<2*s) (sm : s<d) : UniformWitness (twoFamily z w Z d s) s := by
  let K : Finset V := {z,w}
  let F := twoFamily z w Z d s
  intro X hX
  have spec {Y : Finset V} (hY : Y∈F) :
      Y.card=d+1 ∧ twoOwner z w Z s (Y\K)∈Y := mem_family.mp hY
  have cap {Y : Finset V} (hY : Y∈F) : (Y\K).card≤d := by
    have hit := centers_hit (two_owner_mem z w Z s) hY
    have total := card_sdiff_add_card_inter Y K
    have hp : 0<(Y∩K).card := card_pos.mpr hit
    have := (spec hY).1
    omega
  let A := X\K
  have total := card_sdiff_add_card_inter X K
  have xcard := (spec hX).1
  have kc : K.card=2 := by simp [K,zw]
  have ic := card_le_card (inter_subset_right (s₁:=X) (s₂:=K))
  have size : s≤A.card := by dsimp [A]; omega
  have zk : z∈K := by simp [K]
  have wk : w∈K := by simp [K]
  have transfer {B Y : Finset V} (ha : B⊆A) (hy : B⊆Y) : B⊆Y\K :=
    fun i hi => mem_sdiff.mpr ⟨hy hi,(mem_sdiff.mp (ha hi)).2⟩
  by_cases both : z∈X ∧ w∈X
  · obtain ⟨B,hB,hc⟩ := exists_subset_card_eq size
    refine ⟨B,missing_by_centers (K:=K) hB ?_,hc⟩
    intro Y hY dis _
    have sel := (spec hY).2
    unfold twoOwner at sel
    split at sel
    · exact dis z zk both.1 sel
    · exact dis w wk both.2 sel
  have ic1 : (X∩K).card≤1 := by
    by_cases hz : z∈X
    · have hw : w∉X := fun h => both ⟨hz,h⟩
      have bound : X∩K ⊆ {z} := by
        intro i hi
        have ⟨a,b⟩ := mem_inter.mp hi
        simp [K] at b
        rcases b with rfl|rfl
        · simp
        · contradiction
      simpa using card_le_card bound
    · have bound : X∩K ⊆ {w} := by
        intro i hi
        have ⟨a,b⟩ := mem_inter.mp hi
        simp [K] at b
        rcases b with rfl|rfl
        · contradiction
        · simp
      simpa using card_le_card bound
  have ad : A.card=d := by have := cap hX; dsimp [A]; omega
  by_cases high : s≤(A∩Z).card
  · have hz : z∈X := by simpa [A,twoOwner,high] using (spec hX).2
    obtain ⟨B,hB,hc⟩ := exists_subset_card_eq high
    have ba := hB.trans inter_subset_left
    refine ⟨B,missing_by_centers (K:=K) ba ?_,hc⟩
    intro Y hY dis bys
    have sub := subset_inter (transfer ba bys) (hB.trans inter_subset_right)
    have yh : s≤((Y\K)∩Z).card := hc ▸ card_le_card sub
    exact dis z zk hz (by simpa [twoOwner,yh] using (spec hY).2)
  · have hw : w∈X := by simpa [A,twoOwner,high] using (spec hX).2
    have ac := card_sdiff_add_card_inter A Z
    have enough : d-s+1≤(A\Z).card := by omega
    obtain ⟨D,hD,hc⟩ := exists_subset_card_eq enough
    obtain ⟨B,db,ba,bc⟩ := exists_subsuperset_card_eq (hD.trans sdiff_subset)
      (show D.card≤s by omega) size
    refine ⟨B,missing_by_centers (K:=K) ba ?_,bc⟩
    intro Y hY dis bys
    by_cases yh : s≤((Y\K)∩Z).card
    · have sub : D⊆(Y\K)\Z := fun i hi => mem_sdiff.mpr
        ⟨transfer ba bys (db hi),(mem_sdiff.mp (hD hi)).2⟩
      have := card_le_card sub
      have := cap hY
      have := card_sdiff_add_card_inter (Y\K) Z
      omega
    · exact dis w wk hw (by simpa [twoOwner,yh] using (spec hY).2)

end
end UniformWitnesses.Construction
