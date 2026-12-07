import KInversions.LexBlocks
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Finset.Sort

namespace KInversions
open Finset Equiv.Perm
noncomputable section
variable {n : ℕ}

namespace Foata

def orbit (σ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) := by
  classical exact univ.filter (σ.SameCycle x)

theorem mem_orbit {σ : Equiv.Perm (Fin n)} {x y : Fin n} : y∈orbit σ x ↔ σ.SameCycle x y := by
  classical simp [orbit]

def first (σ : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (orbit σ x).min' ⟨x,mem_orbit.mpr (SameCycle.refl σ x)⟩

theorem first_mem (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ.SameCycle (first σ x) x :=
  (mem_orbit.mp (min'_mem (orbit σ x) _)).symm

theorem first_le (σ : Equiv.Perm (Fin n)) (x : Fin n) : first σ x≤x :=
  min'_le (orbit σ x) _ (mem_orbit.mpr (SameCycle.refl σ x))

theorem first_eq {σ : Equiv.Perm (Fin n)} {x y : Fin n} (same : σ.SameCycle x y) : first σ x=first σ y := by
  apply le_antisymm
  · exact min'_le _ _ (mem_orbit.mpr (same.trans (first_mem σ y).symm))
  · exact min'_le _ _ (mem_orbit.mpr (same.symm.trans (first_mem σ x).symm))

@[simp] theorem first_first (σ : Equiv.Perm (Fin n)) (x : Fin n) : first σ (first σ x)=first σ x :=
  first_eq (first_mem σ x)

@[simp] theorem first_next (σ : Equiv.Perm (Fin n)) (x : Fin n) : first σ (σ x)=first σ x :=
  first_eq (by simp [SameCycle.refl])

/-- Distance from the smallest value, walking forward along the cycle. -/
def distance (σ : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  Nat.find (first_mem σ x).exists_nat_pow_eq

theorem distance_spec (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (σ^distance σ x) (first σ x)=x := Nat.find_spec (first_mem σ x).exists_nat_pow_eq

theorem distance_min {σ : Equiv.Perm (Fin n)} {x : Fin n} {j : ℕ} (hits : (σ^j) (first σ x)=x) :
    distance σ x≤j := Nat.find_min' _ hits

theorem distance_lt (σ : Equiv.Perm (Fin n)) (x : Fin n) : distance σ x<orderOf σ := by
  obtain ⟨i,lt,eq⟩ := (first_mem σ x).exists_pow_eq'
  exact (distance_min eq).trans_lt lt

@[simp] theorem distance_first (σ : Equiv.Perm (Fin n)) (x : Fin n) : distance σ (first σ x)=0 :=
  Nat.eq_zero_of_le_zero (distance_min (by simp))

theorem distance_next {σ : Equiv.Perm (Fin n)} (x : Fin n) (h : σ x≠first σ x) :
    distance σ (σ x)=distance σ x+1 := by
  have hi : distance σ (σ x) ≤ distance σ x+1 := distance_min (by
    rw [first_next,pow_succ',mul_apply,distance_spec])
  have pos : distance σ (σ x)≠0 := by
    intro zero
    have eq := distance_spec σ (σ x)
    rw [zero,first_next,pow_zero,one_apply] at eq
    exact h eq.symm
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have reach := distance_spec σ (σ x)
  rw [eq,first_next,pow_succ',mul_apply,σ.injective.eq_iff] at reach
  have := distance_min reach
  omega

theorem distance_last {σ : Equiv.Perm (Fin n)} {x y : Fin n} (same : first σ y=first σ x)
    (wrap : σ x=first σ x) : distance σ y≤distance σ x := by
  by_contra! lt
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (show distance σ x+1≤distance σ y by omega)
  have reach := distance_spec σ y
  have loop : (σ^(distance σ x+1)) (first σ x)=first σ x := by rw [pow_succ',mul_apply,distance_spec,wrap]
  rw [same,eq,add_comm,pow_add,mul_apply,loop,←same] at reach
  have := distance_min reach
  omega

/-- Each orbit is one contiguous block, headed by its minimum; order orbits
by decreasing minimum, and list values within the orbit by forward distance. -/
def key (σ : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  (n-(first σ x).val)*orderOf σ+distance σ x

private theorem key_band {σ : Equiv.Perm (Fin n)} {x y : Fin n} (lt : first σ y<first σ x) :
    key σ x<key σ y := by
  have a := (first σ x).isLt
  have b := (first σ y).isLt
  have h : (n-(first σ x).val)+1≤n-(first σ y).val := by change (first σ y).val<(first σ x).val at lt; omega
  calc _ < (n-(first σ x).val)*orderOf σ+orderOf σ := Nat.add_lt_add_left (distance_lt _ _) _
       _ = ((n-(first σ x).val)+1)*orderOf σ := (Nat.succ_mul _ _).symm
       _ ≤ (n-(first σ y).val)*orderOf σ := Nat.mul_le_mul_right _ h
       _ ≤ _ := Nat.le_add_right _ _

theorem key_lt (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    key σ x<key σ y ↔ first σ y<first σ x ∨ first σ x=first σ y ∧ distance σ x<distance σ y := by
  rcases lt_trichotomy (first σ y) (first σ x) with lt|eq|gt
  · exact iff_of_true (key_band lt) (Or.inl lt)
  · simp [key,eq]
  · have hk := key_band gt
    simp [not_lt_of_ge gt.le,gt.ne,not_lt_of_ge hk.le]

theorem key_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (key σ) := by
  intro x y eq
  have same : first σ x=first σ y := le_antisymm
    (not_lt.mp (fun h => (key_band h).ne eq)) (not_lt.mp (fun h => (key_band h).ne eq.symm))
  have ht : distance σ x=distance σ y := by
    dsimp [key] at eq; rw [same] at eq; exact Nat.add_left_cancel eq
  calc _ = (σ ^ distance σ x) (first σ x) := (distance_spec _ _).symm
       _ = (σ ^ distance σ y) (first σ y) := by rw [same,ht]
       _ = _ := distance_spec _ _

def position (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := by
  let W := univ.image (key σ)
  have card : W.card=n := (card_image_of_injective _ (key_injective σ)).trans (by simp)
  let f (x : Fin n) : W := ⟨key σ x,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq; exact key_injective σ (congrArg Subtype.val eq)
    · rintro ⟨x,hx⟩
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact ⟨y,rfl⟩
  exact (Equiv.ofBijective f bij).trans (W.orderIsoOfFin card).symm.toEquiv

theorem position_lt (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    position σ x<position σ y ↔ first σ y<first σ x ∨ first σ x=first σ y ∧ distance σ x<distance σ y := by
  rw [←key_lt]
  let W := univ.image (key σ)
  have card : W.card=n := (card_image_of_injective _ (key_injective σ)).trans (by simp)
  let f (x : Fin n) : W := ⟨key σ x,mem_image_of_mem _ (mem_univ _)⟩
  change (W.orderIsoOfFin card).symm (f x)<(W.orderIsoOfFin card).symm (f y) ↔ _
  rw [OrderIso.lt_iff_lt]; rfl

end Foata
end
end KInversions
