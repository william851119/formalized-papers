import AlmostNets.ShiftedCells
import AlmostNets.NextDigit

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section
variable {q t d : ℕ} [Fact q.Prime]

namespace BasicBox
def whole (B : BasicBox q d) (t : ℕ) (i : Fin d) := B.depth i/t
def residualDepth (B : BasicBox q d) (t : ℕ) (i : Fin d) := B.depth i%t
def coarseAddress (B : BasicBox q d) (t : ℕ) (i : Fin d) : Fin ((q^t)^(B.whole t i)) :=
  ⟨(B.address i).val/(q^(B.residualDepth t i)),by
    apply (Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : q.Prime).pos _)).mpr
    rw [←pow_mul,←pow_add]
    simp [whole,residualDepth,Nat.div_add_mod]⟩

def bandStart (B : BasicBox q d) (t : ℕ) (i : Fin d) :=
  ((B.address i).val%(q^(B.residualDepth t i)))*q^(extraDigits t (B.depth i))
def bandEnd (B : BasicBox q d) (t : ℕ) (i : Fin d) :=
  ((B.address i).val%(q^(B.residualDepth t i))+1)*q^(extraDigits t (B.depth i))

theorem band_nonempty (B : BasicBox q d) (t : ℕ) (i : Fin d) :
    B.bandStart t i<B.bandEnd t i :=
  (Nat.mul_lt_mul_right (pow_pos (Fact.out : q.Prime).pos _)).mpr (Nat.lt_succ_self _)

theorem bandEnd_le (B : BasicBox q d) {t : ℕ} (ht : 0<t) (i : Fin d) : B.bandEnd t i≤q^t := by
  have ht' : B.residualDepth t i+extraDigits t (B.depth i)=t := Nat.add_sub_of_le (Nat.mod_lt _ ht).le
  calc
    _ ≤ q^(B.residualDepth t i)*q^(extraDigits t (B.depth i)) := Nat.mul_le_mul_right _
      (Nat.mod_lt _ (pow_pos (Fact.out : q.Prime).pos _))
    _ = _ := by rw [←pow_add,ht']
omit [Fact q.Prime] in
theorem coarseLevel_bounds (B : BasicBox q d) {t : ℕ} (ht : 0<t) :
    canonicalLevel t (B.whole t)≤B.level ∧ B.level≤canonicalLevel t (B.whole t)+d*(t-1) := by
  have sum : B.level=canonicalLevel t (B.whole t)+∑ i, B.residualDepth t i := by
    rw [BasicBox.level,canonicalLevel,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.div_add_mod (B.depth i) t).symm
  have le : ∑ i, B.residualDepth t i ≤ d*(t-1) := by
    calc
      _ ≤ ∑ _ : Fin d, (t-1) := Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ ht)
      _ = _ := by simp
  omega
end BasicBox

variable (p : Fin d → Radix q t) (hp : CoprimeRadices p) (B : BasicBox q d)

theorem mem_box_iff_digits (f : Poly q) : radicalPoint p f∈B.carrier ↔
    cellAddress p (B.whole t) f=B.coarseAddress t ∧ ∀ i,
      B.bandStart t i≤((p i).digit ((p i).dropBlocks (B.whole t i) f)).val ∧
      ((p i).digit ((p i).dropBlocks (B.whole t i) f)).val<B.bandEnd t i := by
  rw [BasicBox.carrier,Set.mem_setOf_eq,funext_iff,←forall_and]
  apply forall_congr'
  intro i
  rw [radicalPoint,(p i).coordinate_short_cell,Fin.ext_iff]
  change (p i).blockPrefix (B.whole t i+1) f/q^(extraDigits t (B.depth i))=(B.address i).val ↔ _
  rw [(p i).blockPrefix_snoc]
  have eq : q^t=q^(B.residualDepth t i)*q^(extraDigits t (B.depth i)) := by
    rw [←pow_add,BasicBox.residualDepth,extraDigits,Nat.add_sub_of_le (Nat.mod_lt (B.depth i) (p i).positive).le]
  let x := (p i).digit ((p i).dropBlocks (B.whole t i) f)
  have h := split_digit_band (J:=q^(B.residualDepth t i)) (S:=q^(extraDigits t (B.depth i)))
    (v:=(p i).blockPrefix (B.whole t i) f) (a:=(B.address i).val) (x:=x.val)
    (pow_pos (Fact.out : q.Prime).pos _) (pow_pos (Fact.out : q.Prime).pos _) (x.isLt.trans_eq eq)
  simpa only [←eq,Fin.ext_iff,cellAddress,BasicBox.coarseAddress,BasicBox.bandStart,BasicBox.bandEnd] using h

abbrev Descriptor (q t d : ℕ) := Fin d → Fin (q^t) × Fin (q^t) × Fin (q^t) × Fin (q^t)

def accepts (c : Descriptor q t d) (g : Poly q) : Prop := ∀ i,
  let α : Poly q := (digitCode q t).symm (c i).1
  let δ : Poly q := (digitCode q t).symm (c i).2.1
  (c i).2.2.1.val ≤ ((p i).digit (α+g*δ)).val ∧
    ((p i).digit (α+g*δ)).val ≤ (c i).2.2.2.val

def goodA := canonicalResidue p (B.whole t) hp (B.coarseAddress t)
def goodD := modulus p (B.whole t)

def boxDescriptor (i : Fin d) : Fin (q^t) × Fin (q^t) × Fin (q^t) × Fin (q^t) :=
  ((p i).digit ((p i).dropBlocks (B.whole t i) (goodA p hp B)),
    (p i).digit (goodD p B/(p i).polynomial^(B.whole t i)),
    ⟨B.bandStart t i,(B.band_nonempty t i).trans_le (B.bandEnd_le (p i).positive i)⟩,
    ⟨B.bandEnd t i-1,by have := B.bandEnd_le (p i).positive i; have := B.band_nonempty t i; omega⟩)

theorem boxDescriptor_spec (g : Poly q) :
    radicalPoint p (goodA p hp B+g*goodD p B)∈B.carrier ↔ accepts p (boxDescriptor p hp B) g := by
  rw [mem_box_iff_digits]
  have coarse : cellAddress p (B.whole t) (goodA p hp B+g*goodD p B)=B.coarseAddress t :=
    (canonical_preimage p _ hp _ _).mpr ⟨g,rfl⟩
  rw [and_iff_right coarse]
  apply forall_congr'
  intro i
  let z := (p i).polynomial^(B.whole t i)
  have div : z ∣ goodD p B := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hz := EuclideanDomain.mul_div_cancel' (pow_ne_zero _ (p i).nonzero) div
  have eq : goodA p hp B+g*goodD p B=goodA p hp B+z*(g*(goodD p B/z)) := by
    rw [mul_left_comm z g, hz]
  rw [eq,(p i).dropBlocks_shift,(p i).digit_affine_remainders]
  simp only [z,boxDescriptor,Radix.digit,Equiv.symm_apply_apply]
  have positive := B.band_nonempty t i
  omega

theorem descriptor_card (q t d : ℕ) : Fintype.card (Descriptor q t d)=q^(4*(d*t)) := by
  simp only [Descriptor,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,←pow_add,←pow_mul]
  congr 1
  ring

end
end AlmostNets
