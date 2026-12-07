import CliquePowers.EntropyFinite
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Option

namespace CliquePowers.Entropy
open Finset Real
noncomputable section
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def push (P : Law α) (f : α → β) : Law β := by
  classical
  refine ⟨fun y => ∑ x, if f x=y then P.mass x else 0, fun y => ?_,?_⟩
  · exact sum_nonneg (fun x _ => by split <;> simp [P.nonneg])
  · rw [sum_comm]
    simpa using P.total

theorem push_mass (P : Law α) (f : α → β) (y : β) [DecidableEq β] :
    (push P f).mass y = ∑ x, if f x=y then P.mass x else 0 := by
  classical
  simp only [push]
  apply sum_congr rfl
  intro x _
  by_cases h : f x = y <;> simp [h]

theorem Law.ext_mass {P Q : Law α} (h : ∀ x, P.mass x=Q.mass x) : P=Q := by
  cases P
  cases Q
  congr
  exact funext h

theorem push_expect (P : Law α) (f : α → β) (g : β → ℝ) :
    ∑ y, (push P f).mass y * g y = ∑ x, P.mass x * g (f x) := by
  classical
  simp_rw [push_mass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem push_comp (P : Law α) (f : α → β) (g : β → γ) :
    push (push P f) g = push P (g ∘ f) := by
  classical
  have weights (y : γ) := push_expect P f (fun a => if g a = y then 1 else 0)
  apply Law.ext_mass
  intro y
  calc
    _ = ∑ a, (push P f).mass a * (if g a = y then 1 else 0) := by
      rw [push_mass]; simp [mul_ite]
    _ = ∑ x, P.mass x * (if g (f x) = y then 1 else 0) := weights y
    _ = _ := by
      rw [push_mass]
      apply sum_congr rfl
      intro x _
      by_cases h : g (f x) = y <;> simp [h]

theorem nats_push (P : Law α) (f : α → β) :
    nats (push P f) = -(∑ x, P.mass x * log ((push P f).mass (f x))) := by
  unfold nats term
  rw [sum_neg_distrib,push_expect]

theorem nats_push_inj (P : Law α) (f : α → β) (inj : Function.Injective f) :
    nats (push P f) = nats P := by
  classical
  have eq (x : α) : (push P f).mass (f x) = P.mass x := by simp [push_mass,inj.eq_iff]
  rw [nats_push]
  simp [eq,nats,term]

/-- The law of a random variable with its already determined coordinates. -/
theorem proposition7 (P : Law α) (f : α → β) :
    bits P = bits (push P (fun x => (x,f x))) := by
  unfold bits
  rw [nats_push_inj P _ (fun _ _ h => congrArg Prod.fst h)]

theorem entropy_recover (P : Law α) (X : α → β) (Y : α → γ)
    (enc : β → γ) (dec : γ → β) (he : ∀ a, enc (X a) = Y a) (hd : ∀ a, dec (Y a)=X a) :
    nats (push P X) = nats (push P Y) := by
  classical
  have fibers (a b : α) : X a=X b ↔ Y a=Y b :=
    ⟨fun eq => by simpa [he] using congrArg enc eq,fun eq => by simpa [hd] using congrArg dec eq⟩
  simp only [nats_push,push_mass,fibers]

/-- Entropy of a new observation given the earlier observations, in nats. -/
def given (P : Law α) (X : α → β) (Y : α → γ) :=
  nats (push P (fun a => (Y a,X a))) - nats (push P Y)

/-- Unrevealed coordinates are marked with `none`, so every prefix uses the
same finite alphabet and carries exactly the revealed coordinates. -/
def observed {n : ℕ} (X : Fin n → β) (k : ℕ) (i : Fin n) : Option β :=
  if i.val < k then some (X i) else none

def prefixH {n : ℕ} (P : Law α) (X : α → Fin n → β) (k : ℕ) :=
  nats (push P (fun a => observed (X a) k))

theorem prefixH_zero {n : ℕ} (P : Law α) (X : α → Fin n → β) : prefixH P X 0 = 0 := by
  classical
  have eq (a : α) : observed (X a) 0 = (fun _ => none) := by funext i; simp [observed]
  have mass (a : α) : (push P (fun w => observed (X w) 0)).mass (observed (X a) 0)=1 := by
    rw [push_mass]
    simp_rw [eq]
    simpa using P.total
  rw [prefixH,nats_push]
  simp [mass]

def stepH {n : ℕ} (P : Law α) (X : α → Fin n → β) (i : Fin n) :=
  given P (fun a => X a i) (fun a => observed (X a) i.val)

theorem stepH_eq {n : ℕ} (P : Law α) (X : α → Fin n → β) (i : Fin n) :
    stepH P X i = prefixH P X (i.val+1)-prefixH P X i.val := by
  unfold stepH given prefixH
  congr 1
  have ne : Nonempty α := by
    obtain ⟨a,_⟩ := support_nonempty P
    exact ⟨a⟩
  let defval := X (Classical.choice ne) i
  apply entropy_recover P _ _
    (fun q j => if j=i then some q.2 else q.1 j)
    (fun q => (fun j : Fin n => if j.val < i.val then q j else none, (q i).getD defval))
  · intro a
    funext j
    by_cases e : j=i
    · subst j; simp [observed]
    · have eq : j.val≠i.val := fun h => e (Fin.ext h)
      simp only [e,if_false,observed,show j.val < i.val+1 ↔ j.val < i.val by omega]
  · intro a
    apply Prod.ext
    · funext j
      by_cases h : j.val < i.val
      · simp only [observed,h,show j.val < i.val+1 from by omega,if_true]
      · simp only [observed,h,if_false]
    · simp [observed]

theorem prefixH_full {n : ℕ} (P : Law α) (X : α → Fin n → β) :
    prefixH P X n = nats (push P X) := by
  classical
  have eq (a b : α) : observed (X a) n = observed (X b) n ↔ X a = X b := by
    constructor
    · intro h
      exact funext fun i => by simpa [observed,i.isLt] using congrFun h i
    · intro h; rw [h]
  simp only [prefixH,nats_push,push_mass,eq]

/-- Proposition 6 for a finite sequence of observations, in bits. -/
theorem proposition6 {n : ℕ} (P : Law α) (X : α → Fin n → β) :
    bits (push P X) = ∑ i : Fin n, stepH P X i / log 2 := by
  unfold bits
  rw [←prefixH_full]
  simp only [div_eq_mul_inv,←sum_mul]
  congr 1
  simp_rw [stepH_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k => prefixH P X (k+1)-prefixH P X k)]
  rw [sum_range_sub,prefixH_zero,sub_zero]

end
end CliquePowers.Entropy
