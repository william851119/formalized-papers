import KKEntropy.FlatCountsSlices

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial
open scoped Classical
noncomputable section

private def label (k : ℕ) : (m : ℕ) → Fin (k+m) → Fin m ⊕ Fin k
  | 0, j => .inr j
  | m+1, j => Fin.cases (.inl 0) (fun t => Sum.map Fin.succ id (label k m t)) j

private def slot (k : ℕ) : (m : ℕ) → Fin m ⊕ Fin k → Fin (k+m)
  | 0, .inl j => Fin.elim0 j
  | 0, .inr j => j
  | m+1, .inl j => Fin.cases 0 (fun t => (slot k m (.inl t)).succ) j
  | m+1, .inr j => (slot k m (.inr j)).succ

def splitSlots (k m : ℕ) : Fin (k+m) ≃ Fin m ⊕ Fin k where
  toFun := label k m
  invFun := slot k m
  left_inv j := by
    induction m with
    | zero => rfl
    | succ m ih =>
      refine Fin.cases rfl (fun t => ?_) j
      have h := ih t
      cases e : label k m t <;> simp [label,e,slot] at h ⊢ <;> exact h
  right_inv j := by
    induction m with
    | zero => rcases j with j|j; exact Fin.elim0 j; rfl
    | succ m ih =>
      rcases j with j|j
      · refine Fin.cases rfl (fun t => ?_) j
        simp [slot,label,ih]
      · simp [slot,label,ih]

theorem coordinates_split {T : Type*} {k m : ℕ} (a : Fin m → T) (b : Fin k → T) (j : Fin (k+m)) :
    coordinates a b j = Sum.elim a b (splitSlots k m j) := by
  change _ = Sum.elim a b (label k m j)
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Fin.cases rfl (fun t => ?_) j
    simp only [coordinates,Fin.cons_succ,label,Fin.cases_succ]
    rw [ih]
    cases label k m t <;> rfl

theorem exponent_apply {k m : ℕ} (a : Fin m → ℕ) (b : Exponent k) (j : Fin (k+m)) :
    exponent a b j = coordinates a b j := by
  induction m with
  | zero => rfl
  | succ m ih => exact Fin.cases rfl (fun t => ih _ t) j

variable {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℕ)
abbrev Blocks := (i : I) × Fin (d i)
abbrev Outside (i : I) := {z : Blocks d // z.1≠i}

def blockSlots (i : I) : (Outside d i ⊕ Fin (d i)) ≃ Blocks d where
  toFun := Sum.elim Subtype.val (fun b : Fin (d i) => (⟨i,b⟩ : Blocks d))
  invFun z := if h : z.1=i then .inr (Fin.cast (congrArg d h) z.2) else .inl ⟨z,h⟩
  left_inv := by
    rintro (⟨⟨j,b⟩,ne⟩|b)
    · simp [ne]
    · simp
  right_inv := by
    rintro ⟨j,b⟩
    by_cases h : j=i
    · subst j; simp
    · simp [h]

def perm (i : I) : Fin (d i+Fintype.card (Outside d i)) ≃ Blocks d :=
  (splitSlots ..).trans ((Equiv.sumCongr (Fintype.equivFin (Outside d i)).symm (Equiv.refl _)).trans
    (blockSlots d i))

def full (u : ∀ i,Exponent (d i)) : Blocks d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun z => u z.1 z.2)

def otherOrders (u : ∀ i,Exponent (d i)) (i : I) (t : Fin (Fintype.card (Outside d i))) : ℕ :=
  full d u ((Fintype.equivFin (Outside d i)).symm t).val

theorem perm_update (u : ∀ i,Exponent (d i)) (i : I) (b : Exponent (d i)) :
    Finsupp.equivMapDomain (perm d i) (exponent (otherOrders d u i) b) =
      full d (Function.update u i b) := by
  ext j
  obtain ⟨t,rfl⟩ := (perm d i).surjective j
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,exponent_apply,coordinates_split]
  cases e : splitSlots (d i) (Fintype.card (Outside d i)) t with
  | inl s =>
    have ne := ((Fintype.equivFin (Outside d i)).symm s).property
    simp [perm,e,blockSlots,full,otherOrders,ne]
  | inr s => simp [perm,e,blockSlots,full]

theorem perm_same (u : ∀ i,Exponent (d i)) (i : I) :
    Finsupp.equivMapDomain (perm d i) (exponent (otherOrders d u i) (u i))=full d u := by
  simpa using perm_update d u i (u i)

omit [DecidableEq I] in
theorem full_degree (u : ∀ i,Exponent (d i)) :
    (full d u).degree=∑ i,(u i).degree := by
  simp [full,Finsupp.degree_eq_sum,Fintype.sum_sigma]

/-- A displacement in one flat has zero coordinates in the other two blocks. -/
def onBlock {K : Type*} [Zero K] (i : I) (y : Fin (d i) → K) (z : Blocks d) : K :=
  if h : z.1=i then y (Fin.cast (congrArg d h) z.2) else 0

theorem onBlock_perm {K : Type*} [Zero K] (i : I) (y : Fin (d i) → K) :
    (onBlock d i y) ∘ (perm d i) = coordinates 0 y := by
  funext t
  rw [coordinates_split]
  cases e : splitSlots (d i) (Fintype.card (Outside d i)) t with
  | inl s => simp [Function.comp_apply,perm,e,blockSlots,onBlock,((Fintype.equivFin (Outside d i)).symm s).property]
  | inr s =>
    have eq : perm d i t=(⟨i,s⟩:Blocks d) := by simp [perm,e,blockSlots]
    change onBlock d i y (perm d i t)=y s
    rw [eq]
    simp [onBlock]

end
end KKEntropy.Questions.FlatCounts.Jets
