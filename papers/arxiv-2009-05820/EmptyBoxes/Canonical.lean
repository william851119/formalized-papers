import EmptyBoxes.Radical
import EmptyBoxes.GoodBoxes
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.EquivFin

namespace EmptyBoxes
open Finset

/-- The Chinese remainder bijection on the initial period of pairwise coprime moduli. -/
noncomputable def residueEquiv {d : ℕ} (m : Fin d → ℕ) (hm : ∀ i, 0<m i)
    (co : Pairwise (fun i j => (m i).Coprime (m j))) :
    Fin (∏ i,m i) ≃ (∀ i, Fin (m i)) := by
  let f (x : Fin (∏ i,m i)) (i : Fin d) : Fin (m i) := ⟨x.val%m i,Nat.mod_lt _ (hm i)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_,?_⟩)
  · intro a
    let good := fun i (_ : i∈(univ:Finset (Fin d))) => (hm i).ne'
    have cop : Set.Pairwise (↑(univ:Finset (Fin d))) (fun i j => (m i).Coprime (m j)) :=
      fun _ _ _ _ h => co h
    let c := Nat.chineseRemainderOfFinset (fun i => (a i).val) m univ good cop
    refine ⟨⟨c,Nat.chineseRemainderOfFinset_lt_prod _ _ good cop⟩,?_⟩
    funext i
    apply Fin.ext
    exact Eq.trans (c.property i (mem_univ i)) (Nat.mod_eq_of_lt (a i).isLt)
  · simp [Fintype.card_pi]

@[simp] theorem residueEquiv_apply {d : ℕ} (m : Fin d → ℕ) (hm co)
    (x : Fin (∏ i,m i)) (i : Fin d) :
    ((residueEquiv m hm co x i):ℕ) = x.val%m i := rfl

def halton {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime) (x : ℕ) : Point d :=
  fun i => (radical (p i) (hp i).one_lt x : ℝ)

theorem halton_inCube {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime) (x : ℕ) :
    inCube (halton p hp x) := by
  intro i
  have r := radical_range (hp i).one_lt x
  unfold halton
  constructor
  · exact_mod_cast r.1
  · exact_mod_cast r.2.le

theorem primePowerCoprime {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (k : Fin d → ℕ) :
    Pairwise (fun i j => (p i^k i).Coprime (p j^k j)) :=
  fun i j h => (((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne h)).pow_left _).pow_right _

namespace GoodPair
variable {d n : ℕ} {p : Fin d → ℕ} (G : GoodPair p n)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)

noncomputable def startFin : Fin G.step :=
  (residueEquiv (fun i => p i^G.k i) (fun i => pow_pos (hp i).pos _) (primePowerCoprime hp hinj G.k)).symm
    (fun i => ⟨reverseDigits (p i) (G.k i) (G.a i),reverseDigits_lt (hp i).pos _ _⟩)

noncomputable def start : ℕ := (G.startFin hp hinj).val

theorem start_lt : G.start hp hinj < G.step := (G.startFin hp hinj).isLt

theorem start_mod (i : Fin d) :
    G.start hp hinj % (p i^G.k i) = reverseDigits (p i) (G.k i) (G.a i) := by
  let e := residueEquiv (fun i => p i^G.k i) (fun i => pow_pos (hp i).pos _) (primePowerCoprime hp hinj G.k)
  let a (i : Fin d) : Fin (p i^G.k i) := ⟨reverseDigits (p i) (G.k i) (G.a i),reverseDigits_lt (hp i).pos _ _⟩
  exact congrArg (fun r => (r i:ℕ)) (e.apply_symm_apply a)

theorem canonical_preimage (x : ℕ) :
    (∀ i, (G.a i:ℝ)/(p i:ℝ)^G.k i ≤ halton p hp x i ∧
      halton p hp x i < (G.a i+1:ℝ)/(p i:ℝ)^G.k i) ↔
      ∃ k : ℕ, x=G.start hp hinj+k*G.step := by
  let m := fun i => p i^G.k i
  let e := residueEquiv m (fun i => pow_pos (hp i).pos _) (primePowerCoprime hp hinj G.k)
  have dvdm (i : Fin d) : m i∣G.step := Finset.dvd_prod_of_mem _ (mem_univ i)
  have hcoord i : ((G.a i:ℝ)/(p i:ℝ)^G.k i ≤ halton p hp x i ∧
      halton p hp x i < (G.a i+1:ℝ)/(p i:ℝ)^G.k i) ↔ x%m i=G.start hp hinj%m i := by
    unfold halton
    rw [radical_cell (hp i).one_lt,show G.start hp hinj %m i = _ from G.start_mod hp hinj i]
    dsimp [m]
    constructor
    · intro eq
      rw [←eq,reverseDigits_reverse (hp i).pos]
    · intro eq
      rw [←reverseDigits_mod _ _ x,eq,reverseDigits_reverse (hp i).pos,Nat.mod_eq_of_lt (G.address i)]
  constructor
  · intro H
    let y : Fin G.step := ⟨x%G.step,Nat.mod_lt _ (G.step_pos (fun i => (hp i).pos))⟩
    have same : y=G.startFin hp hinj := by
      apply e.injective
      funext i
      apply Fin.ext
      change x%G.step%m i=G.start hp hinj%m i
      rw [Nat.mod_mod_of_dvd _ (dvdm i)]
      exact (hcoord i).mp (H i)
    have eq : x%G.step=G.start hp hinj := congrArg Fin.val same
    exact ⟨x/G.step,by rw [←eq,Nat.add_comm,Nat.div_add_mod']⟩
  · rintro ⟨j,hj⟩ i
    apply (hcoord i).mpr
    rw [hj]
    have hzero : j*G.step ≡ 0 [MOD m i] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvdm i) j)
    change G.start hp hinj+j*G.step ≡ G.start hp hinj [MOD m i]
    simpa only [add_zero] using hzero.add_left (G.start hp hinj)

end GoodPair
end EmptyBoxes
