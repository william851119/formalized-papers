import CliquePowers.EntropyDecrement
import CliquePowers.EntropyConditionalLaw

namespace CliquePowers.Entropy
open Finset Real
noncomputable section
variable {α : Type*} [Fintype α]

theorem two_rpow_bits (h : ℝ) : (2:ℝ)^(h/log 2) = exp h := by
  rw [rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- The two branches of the independent selector in Lemma 8. -/
def bernoulli (p : ℝ) (lo : 0≤p) (hi : p≤1) : Law Bool :=
  ⟨fun b => if b then p else 1-p,fun b => by cases b <;> simp [lo,hi],
    by simp⟩

theorem bernoulli_bits (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    bits (bernoulli p lo hi) = -p*(log p / log 2) - (1-p)*(log (1-p)/log 2) := by
  simp [bits,nats,bernoulli,term]
  ring

/-- Independent sampling on a product of finite spaces. -/
def independentPair {β : Type*} [Fintype β] (P : Law α) (Q : Law β) : Law (α×β) :=
  ⟨fun z => P.mass z.1 * Q.mass z.2,fun z => mul_nonneg (P.nonneg _) (Q.nonneg _),
   by simp [Fintype.sum_prod_type,←mul_sum,Q.total,P.total]⟩

/-- Selecting an observation using an independent Bernoulli draw has exactly
the mixture law used in the entropy calculation of Lemma 8. -/
theorem independent_selector {β : Type*} [Fintype β] (P : Law α) (X Y : α → β)
    (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    push (independentPair P (bernoulli p lo hi)) (fun az => if az.2 then X az.1 else Y az.1) =
      mix (push P X) (push P Y) p (1-p) lo (sub_nonneg.mpr hi) (by ring) := by
  classical
  apply Law.ext_mass
  intro b
  simp only [push_mass,mix,independentPair,bernoulli,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,if_false,if_true,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases hx : X a=b <;> by_cases hy : Y a=b <;> simp [hx,hy] <;> ring

variable {n : ℕ} {V : Fin n → Type*} [∀ i, Fintype (V i)]

/-- The revealed coordinates of a vector whose coordinates may take
values in different alphabets. -/
def prefixVector (z : (i : Fin n) → V i) (k : ℕ) (i : Fin n) : Option (V i) :=
  if i.val < k then some (z i) else none

omit [∀ i, Fintype (V i)] in
theorem prefixVector_eq_iff (u v : (i : Fin n) → V i) (k : ℕ) :
    prefixVector u k = prefixVector v k ↔ ∀ i, i.val < k → u i=v i := by
  constructor
  · intro h i lt
    simpa only [prefixVector,if_pos lt,Option.some.injEq] using congrFun h i
  · intro h
    funext i
    by_cases hi : i.val < k <;> simp [prefixVector,h,hi]

/-- Proposition 6 with a separate finite alphabet for every coordinate. -/
theorem proposition6_general (P : Law α) (X : α → (i : Fin n) → V i) :
    bits (push P X) = ∑ i : Fin n,
      given P (fun a => X a i) (fun a => prefixVector (X a) i.val) / log 2 := by
  classical
  let Y (a : α) (i : Fin n) : Σ j, V j := ⟨i,X a i⟩
  have labeled (a b : α) (i : Fin n) : Y a i=Y b i ↔ X a i=X b i :=
    by simp [Y]
  have vector := nats_fibers P X Y (fun a b => by
    simp only [funext_iff,labeled])
  have earlier (a b : α) (i : Fin n) : observed (Y a) i.val = observed (Y b) i.val ↔
      prefixVector (X a) i.val = prefixVector (X b) i.val := by
    simp only [observed_eq_iff,prefixVector_eq_iff,labeled]
  have step (i : Fin n) : stepH P Y i =
      given P (fun a => X a i) (fun a => prefixVector (X a) i.val) := by
    unfold stepH given
    congr 1
    · apply nats_fibers
      intro a b
      simp only [Prod.mk.injEq,earlier,labeled]
    · apply nats_fibers
      exact fun a b => earlier a b i
  have eq := proposition6 P Y
  simp only [bits,←vector,step] at eq
  exact eq

end
end CliquePowers.Entropy
