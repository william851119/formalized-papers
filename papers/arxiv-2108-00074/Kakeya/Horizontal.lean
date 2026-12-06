import Kakeya.Lines
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! §4. Complete all horizontal directions and average over translations. -/

namespace Kakeya
noncomputable section
open Finset

def translate {G : Type*} [AddCommGroup G] (B : Finset G) (t : G) : Finset G :=
  B.map (Equiv.addRight t).toEmbedding

@[simp] theorem mem_translate {G : Type*} [AddCommGroup G] {x t : G} {B : Finset G} :
    x ∈ translate B t ↔ x-t ∈ B := by
  classical
  rw [translate, Finset.mem_map]
  change (∃ y ∈ B, y+t=x) ↔ _ 
  exact ⟨fun ⟨y,hy,h⟩ ↦ by simpa [←h] using hy,fun h ↦ ⟨_,h, sub_add_cancel ..⟩⟩

theorem translation_mean_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) :
    (∑ t : G, ((A ∪ translate B t).card : ℝ)) =
      Fintype.card G * (A.card + (B.card : ℝ)) - A.card * B.card := by
  classical
  have fiber (p : G) : (∑ t : G, if p-t ∈ B then (1:ℝ) else 0) = B.card := by
    calc
      _ = ∑ y : G, if y ∈ B then (1:ℝ) else 0 :=
        Fintype.sum_equiv (Equiv.subLeft p) _ _ (fun _ ↦ rfl)
      _ = _ := by simp
  have inter (t : G) : ((A ∩ translate B t).card : ℝ) =
      ∑ p ∈ A, if p-t ∈ B then (1:ℝ) else 0 := by
    simp only [Finset.sum_boole, Nat.cast_inj]
    congr 1
    ext p
    simp
  have each (t : G) : ((A ∪ translate B t).card : ℝ) =
      A.card + (B.card : ℝ) - ∑ p ∈ A, if p-t ∈ B then (1:ℝ) else 0 := by
    have ho := Finset.card_union_add_card_inter A (translate B t)
    rw [← inter]
    have hB : (translate B t).card = B.card := Finset.card_map _
    rw [hB] at ho
    exact sub_eq_of_eq_add (by exact_mod_cast ho.symm) |>.symm
  simp_rw [each]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp [fiber, mul_add]

theorem exists_translation_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) :
    ∃ t : G, ((A ∪ translate B t).card : ℝ) ≤ A.card + B.card *
      (1 - A.card / (Fintype.card G : ℝ)) := by
  classical
  have hq : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Exists.imp (fun t ht ↦ ht.2)
    (Finset.exists_le_of_sum_le (s:=Finset.univ) Finset.univ_nonempty (f:=fun t : G ↦
      ((A ∪ translate B t).card:ℝ)) (g:=fun _ ↦ A.card + B.card *
      (1 - A.card / (Fintype.card G : ℝ))) ?_)
  rw [translation_mean_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

private def flatEmbedding {F : Type*} [Field F] (n : ℕ) :
    (Fin n → F) ↪ (Fin (n+1) → F) :=
  ⟨fun x ↦ (Fin.cons (0:F) x : Fin (n+1) → F),
    fun x y h ↦ funext (fun i ↦ by simpa using congrFun h i.succ)⟩

def horizontal {F : Type*} [Field F] {n : ℕ} (B : Finset (Fin n → F)) :
    Finset (Fin (n+1) → F) := B.map (flatEmbedding n)

@[simp] theorem horizontal_card {F : Type*} [Field F] {n : ℕ} (B : Finset (Fin n → F)) :
    (horizontal B).card = B.card := Finset.card_map _

theorem horizontal_completion {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (A : Finset (Fin (n+1) → F)) (B : Finset (Fin n → F))
    (hA : IsAlmostKakeya (F:=F) (n:=n) A) (hB : IsKakeya (F:=F) (n:=n) B)
    (u : Fin (n+1) → F) : IsKakeya (F:=F) (n:=n+1) (A ∪ translate (horizontal B) u : Finset _) := by
  classical
  intro b hb
  by_cases hz : b 0 = 0
  · have hn : (fun i : Fin n ↦ b i.succ) ≠ 0 := by
      intro he
      apply hb
      funext i
      exact Fin.cases hz (fun j ↦ congrFun he j) i
    obtain ⟨a,ha⟩ := hB _ hn
    refine ⟨Fin.cons 0 a + u, fun t ↦ Finset.mem_union_right A (mem_translate.mpr ?_)⟩
    apply Finset.mem_map.mpr
    refine ⟨_, ha t, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [flatEmbedding, linePoint, hz]
    ring
  · obtain ⟨a,ha⟩ := hA (fun i ↦ b i.succ / b 0)
    refine ⟨a, fun t ↦ Finset.mem_union_left _ ?_⟩
    convert ha (t*b 0) using 1
    funext i
    refine Fin.cases (by simp [linePoint]) (fun j ↦ ?_) i
    simp [linePoint, hz, mul_assoc, mul_comm (b 0)]

end
end Kakeya
