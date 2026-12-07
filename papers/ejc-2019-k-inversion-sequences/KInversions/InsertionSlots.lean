import KInversions.ColoredInsertion
import KInversions.Arrays
import KInversions.BlockEncoding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

namespace KInversions
variable {n k : ℕ}

abbrev GrowthSlot (n k : ℕ) := Option (Fin n × Fin k)

/-- A gap permutation sends a block head to the end of its block. The last
index is a sentinel for insertion before the first block. -/
def slotGap (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n+1))) :
    GrowthSlot n k → Fin (n+1)
  | none => τ (Fin.last n)
  | some (v, _) => τ (π.symm v).castSucc

def slotColor (hk : 0 < k) : GrowthSlot n k → Fin k
  | none => ⟨0,hk⟩
  | some (_,c) => c

theorem slotGap_zero (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n+1)))
    (front : τ (Fin.last n) = 0) (s : GrowthSlot n k) :
    slotGap π τ s = 0 ↔ s = none := by
  cases s with
  | none => simp [slotGap, front]
  | some pair =>
    rcases pair with ⟨v,c⟩
    simp [slotGap, ←front]

private theorem slot_eq (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n+1))) (hk : 0 < k)
    {s t : GrowthSlot n k} (h : slotGap π τ s = slotGap π τ t)
    (c : slotColor hk s = slotColor hk t) : s=t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t =>
      have eq := τ.injective h
      exact False.elim ((Fin.castSucc_lt_last (π.symm t.1)).ne eq.symm)
  | some s =>
    cases t with
    | none => simp [slotGap] at h
    | some t =>
      obtain ⟨v,a⟩ := s
      obtain ⟨w,b⟩ := t
      have e : v=w := by simpa [slotGap] using h
      have : a=b := c
      simp [e,this]

/-- Insert the maximum at the selected gap; the slot carries its new color. -/
def extendColored (B : BlockPerm n k) (s : GrowthSlot n k) (hk : 0 < k)
    (τ : Equiv.Perm (Fin (n+1))) (front : τ (Fin.last n)=0) : BlockPerm (n+1) k where
  perm := insertLargest B.perm (slotGap B.perm τ s)
  color := Fin.lastCases (slotColor hk s) B.color
  color_min i hi := by
    let r := slotGap B.perm τ s
    by_cases e : i = r
    · subst i
      have zero := (insertLargest_new_record _ _).mp hi
      have sn := (slotGap_zero B.perm τ front s).mp zero
      subst s
      simp [r,slotColor]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    simpa [r] using B.color_min j ((insertLargest_old_record _ _ _).mp hi)

private def invSnoc (n k : ℕ) : InvSeq (n+1) k ≃ InvSeq n k × Fin (n*k+1) where
  toFun e := ⟨fun i => e i.castSucc, e (Fin.last n)⟩
  invFun a := Fin.lastCases a.2 a.1
  left_inv e := by funext i; exact Fin.lastCases (by simp) (fun j => by simp) i
  right_inv a := by ext i <;> simp

theorem growth_card (n k : ℕ) (hk : 0<k) :
    Fintype.card (BlockPerm n k × GrowthSlot n k) = Fintype.card (BlockPerm (n+1) k) := by
  let e (m : ℕ) : InvSeq m k ≃ BlockPerm m k := (phi hk).trans alpha
  rw [←Fintype.card_congr (e (n+1)),Fintype.card_congr (invSnoc n k)]
  simp [GrowthSlot, Fintype.card_congr (e n)]

theorem extendColored_injective (hk : 0 < k)
    (τ : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n+1))) (front : ∀ π, τ π (Fin.last n)=0) :
    Function.Injective (fun a : BlockPerm n k × GrowthSlot n k =>
      extendColored a.1 a.2 hk (τ a.1.perm) (front _)) := by
  rintro ⟨B,s⟩ ⟨C,t⟩ e
  let r := slotGap B.perm (τ B.perm) s
  let u := slotGap C.perm (τ C.perm) t
  have perms := congrArg BlockPerm.perm e
  change insertLargest B.perm r = insertLargest C.perm u at perms
  have smaller := congrArg (fun p : Equiv.Perm (Fin (n+1)) => (removeRank p.symm).symm) perms
  have old : B.perm = C.perm := by simpa [insertLargest] using smaller
  have gap := congrArg (fun p : Equiv.Perm (Fin (n+1)) => p.symm (Fin.last n)) perms
  have same : r = u := by simpa [insertLargest] using gap
  have color := congrArg BlockPerm.color e
  have blocks : B = C := by
    apply BlockPerm.ext old
    funext v
    simpa [extendColored] using congrFun color v.castSucc
  subst C
  have c : slotColor hk s = slotColor hk t := by
    simpa [extendColored] using congrFun color (Fin.last n)
  exact Prod.ext rfl (slot_eq B.perm (τ B.perm) hk same c)

end KInversions
