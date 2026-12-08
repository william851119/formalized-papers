import KKEntropy.Fibers
import KKEntropy.Neighbors

namespace KKEntropy
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {c : ℕ → ℕ}

/-- The distribution on a finite nonempty set, keeping its elements as the sample space. -/
def draw {W : Type*} (s : Finset W) (ne : s.Nonempty) : Law s :=
  uniform univ (univ_nonempty_iff.mpr (by obtain ⟨w,hw⟩ := ne; exact ⟨⟨w,hw⟩⟩))

theorem draw_mass {W : Type*} (s : Finset W) (ne : s.Nonempty) (w : s) :
    (draw s ne).mass w = (s.card : ℝ)⁻¹ := by simp [draw,uniform_mass]

theorem draw_nats {W : Type*} (s : Finset W) (ne : s.Nonempty) :
    nats (draw s ne) = log s.card := by
  have p : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ne)).ne'
  simp [nats,draw_mass,term,field,p]

theorem draw_push_mass {W X : Type*} (s : Finset W) (ne : s.Nonempty)
    [Fintype X] [DecidableEq X] (f : s → X) (x : X) (p : W→Prop) [DecidablePred p]
    (agrees : ∀ w : s, f w=x ↔ p w) :
    (push (draw s ne) f).mass x = ((s.filter p).card : ℝ)*(s.card:ℝ)⁻¹ := by
  classical
  rw [push_mass]
  simp_rw [draw_mass,agrees]
  rw [←sum_filter, sum_const,nsmul_eq_mul]
  congr 2
  exact_mod_cast card_bij (fun (w : s) _ => w.val)
    (fun w hw => mem_filter.mpr ⟨w.property,(mem_filter.mp hw).2⟩)
    (fun _ _ _ _ he => Subtype.ext he)
    (fun w hw => ⟨⟨w,(mem_filter.mp hw).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,rfl⟩)

namespace Forbidding
variable (F : Forbidding V d c) (B : Finset (Finset V))

abbrev Letters := ↥(B.biUnion id)

def entry (w : F.family B) (i : Fin d) : Letters B := by
  refine ⟨w.val i,?_⟩
  obtain ⟨S,hS,hw⟩ := mem_biUnion.mp w.property
  exact mem_biUnion.mpr ⟨S,hS,(F.mem_tuples.mp hw).1 i⟩

@[simp] theorem entry_val (w : F.family B) (i : Fin d) : (F.entry B w i).val = w.val i := rfl

def readPrefix {k : ℕ} (h : k≤d) (w : F.family B) : Fin k → Letters B :=
  initial h (F.entry B w)

def word {k : ℕ} (u : Fin k→Letters B) : Fin k→V := fun i => (u i).val

@[simp] theorem word_read {k : ℕ} (h : k≤d) (w : F.family B) :
    word B (F.readPrefix B h w) = initial h w.val := rfl

theorem word_injective {k : ℕ} : Function.Injective (word B (k := k)) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

@[simp] theorem word_snoc {k : ℕ} (u : Fin k→Letters B) (x : Letters B) :
    word B (Fin.snoc u x) = Fin.snoc (word B u) x.val := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [word]

variable (ne : (F.family B).Nonempty)

def prefixLaw {k : ℕ} (h : k≤d) : Law (Fin k→Letters B) :=
  push (draw _ ne) (F.readPrefix B h)

theorem prefixLaw_mass {k : ℕ} (h : k≤d) (u : Fin k→Letters B) :
    (F.prefixLaw B ne h).mass u =
      (((F.family B).filter fun w => initial h w=word B u).card:ℝ)*((F.family B).card:ℝ)⁻¹ := by
  apply draw_push_mass
  intro w
  exact (word_injective B).eq_iff.symm

theorem prefixLaw_pos {k : ℕ} (h : k≤d) (u : Fin k→Letters B) :
    0<(F.prefixLaw B ne h).mass u ↔ ∃ w∈F.family B, initial h w=word B u := by
  rw [F.prefixLaw_mass, mul_pos_iff_of_pos_right (inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ne))),
    Nat.cast_pos, card_pos, filter_nonempty_iff]

/-- Entropy in nats of the first k letters of the uniformly chosen tuple. -/
def profile (k : ℕ) := if h : k≤d then nats (F.prefixLaw B ne h) else 0

theorem profile_eq {k : ℕ} (h : k≤d) : F.profile B ne k = nats (F.prefixLaw B ne h) := by
  simp [profile,h]

theorem profile_zero : F.profile B ne 0 = 0 := by
  rw [F.profile_eq B ne (Nat.zero_le _)]
  let P := F.prefixLaw B ne (Nat.zero_le d)
  have h : ∀ a, P.mass a=1 := fun a => by simpa [Finset.univ_unique,Subsingleton.elim default a] using P.total
  change (∑ a, term (P.mass a))=0
  simp [h,term]

theorem profile_full : F.profile B ne d=log (F.family B).card := by
  rw [F.profile_eq B ne le_rfl,prefixLaw,nats_push_inj,draw_nats]
  intro a b h
  exact Subtype.ext (congrArg (word B) h)

def shadow {k : ℕ} (h : k≤d) : Finset (Fin k→V) := (F.family B).image (initial h)

theorem profile_shadow {k : ℕ} (h : k≤d) : F.profile B ne k ≤ log (F.shadow B h).card := by
  rw [F.profile_eq B ne h]
  apply (support_bound _).1.trans
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty _)))
  exact_mod_cast card_le_card_of_injOn (word B) (fun u hu => by
    obtain ⟨w,hw,eq⟩ := (F.prefixLaw_pos B ne h u).mp ((mem_support _ _).mp hu)
    exact mem_image.mpr ⟨w,hw,eq⟩) (word_injective B).injOn

end Forbidding
end
end KKEntropy
