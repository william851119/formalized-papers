import NearlyEven.ChildSpec

namespace NearlyEven
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ}

theorem Instance.fails_congr_of {J H : Instance V p n} {ω τ : Coord V→Bit}
    (Xeq : J.X=H.X) (Beq : J.B=H.B) (Feq : J.F=H.F) (eq : J.graph ω=H.graph τ)
    (bits : ∀v∈J.B,ω (.inr v)=τ (.inr v)) : J.fails ω ↔ H.fails τ := by
  unfold Instance.fails
  rw [←Feq,←Beq]
  apply exists_congr
  intro U
  have labels : ∀v∈U∪J.B,J.labels ω U v=H.labels τ U v := by
    intro v hv
    by_cases u : v∈U
    · simp [Instance.labels,u]
    · simp [Instance.labels,u,labelAfter,Xeq,eq,bits v ((mem_union.mp hv).resolve_left u)]
  have pr : stateParity (J.graph ω) (U∪J.B) (J.labels ω U)=stateParity (H.graph τ) (U∪J.B) (H.labels τ U) := by
    unfold stateParity
    rw [eq,sum_congr rfl labels]
  rw [pr]
  have gr : Good (J.graph ω) (U∪J.B) (J.labels ω U) ↔ Good (H.graph τ) (U∪J.B) (H.labels τ U) :=
    ⟨fun h=>h.congr (fun _ _ _ _=>by rw [eq]) labels,
     fun h=>h.congr (fun _ _ _ _=>by rw [eq]) (fun v hv=>(labels v hv).symm)⟩
  rw [gr]

theorem Instance.fails_congr (J : Instance V p n) {ω τ : Coord V→Bit} (eq : J.graph ω=J.graph τ)
    (bits : ∀v∈J.B,ω (.inr v)=τ (.inr v)) : J.fails ω ↔ J.fails τ :=
  Instance.fails_congr_of rfl rfl rfl eq bits

omit [Fintype V] [DecidableEq V] in
private theorem decode_adj_bit (x : Pair V→Bit) {u v : V} (ne : u≠v) :
    (decode x).Adj u v ↔ x (pair u v ne)=1 := decode_edge x (pair u v ne)

theorem Instance.graph_congr (J : Instance V p n) {ω τ : Coord V→Bit}
    (pairs : ∀u v (ne : u≠v), ¬(u∈J.X ∧ v∈J.X) →
      ω (.inl (pair u v ne))=τ (.inl (pair u v ne))) : J.graph ω=J.graph τ := by
  ext u v
  by_cases inside : u∈J.X ∧ v∈J.X
  · simp [Instance.graph,inside]
  by_cases eq : u=v
  · subst v; simp
  simp only [Instance.graph,if_neg inside]
  rw [decode_adj_bit _ eq,decode_adj_bit _ eq,pairs u v eq inside]

namespace ChildSpec
variable {J : Instance V p n} {A C D : Finset V} {F : Finset (Finset V)} (s : ChildSpec J A C D F)

include s in
theorem dIn : D⊆J.B := fun _ hv=>s.partition ▸ mem_union_left _ (mem_union_left _ hv)

theorem child_graph (ω : Coord V→Bit) : (s.child ω).graph (childTape J A C D ω)=(J.graph ω).induce (↑(A∪C):Set V) := by
  ext u v
  by_cases inner : u.val∈A ∧ v.val∈A
  · change (if u∈pull (A∪C) A ∧ v∈pull (A∪C) A then _ else _) ↔ _
    rw [if_pos ⟨mem_pull.mpr inner.1,mem_pull.mpr inner.2⟩]; rfl
  have notInner : ¬(u∈pull (A∪C) A ∧ v∈pull (A∪C) A) := by simpa using inner
  by_cases eq : u=v
  · subst v; simp
  have ne : u.val≠v.val := fun eqv=>eq (Subtype.ext eqv)
  have notX : ¬(u.val∈J.X ∧ v.val∈J.X) := fun h=>disjoint_left.mp J.disjoint h.1 (s.inB u.prop)
  change (if u∈pull (A∪C) A ∧ v∈pull (A∪C) A then _ else _) ↔
      (if u.val∈J.X ∧ v.val∈J.X then _ else _)
  rw [if_neg notInner,if_neg notX]
  change (decode (fun e=>childTape J A C D ω (.inl e))).Adj u v ↔ (decode (fun e=>ω (.inl e))).Adj u.val v.val
  rw [decode_adj_bit _ eq,decode_adj_bit _ ne]
  rfl

theorem child_fails_congr {ω ω' : Coord V→Bit} {τ τ' : Coord ↥(A∪C)→Bit}
    (shared : ∀u∈A,∀v∈A,(J.graph ω).Adj u v ↔ (J.graph ω').Adj u v)
    (pairs : ∀u v : ↥(A∪C),∀ne : u≠v, ¬(u.val∈A ∧ v.val∈A) →
      τ (.inl (pair u v ne))=τ' (.inl (pair u v ne)))
    (bits : ∀v : ↥(A∪C), v.val∈C → τ (.inr v)=τ' (.inr v)) :
    (s.child ω).fails τ ↔ (s.child ω').fails τ' := by
  apply Instance.fails_congr_of (J:=s.child ω) (H:=s.child ω') rfl rfl rfl _ (fun v hv=>bits v (mem_pull.mp hv))
  ext u v
  by_cases inside : u.val∈A ∧ v.val∈A
  · have hc : u∈pull (A∪C) A ∧ v∈pull (A∪C) A := ⟨mem_pull.mpr inside.1,mem_pull.mpr inside.2⟩
    change (if u∈pull (A∪C) A ∧ v∈pull (A∪C) A then _ else _) ↔
      (if u∈pull (A∪C) A ∧ v∈pull (A∪C) A then _ else _)
    rw [if_pos hc,if_pos hc]; exact shared _ inside.1 _ inside.2
  by_cases eq : u=v
  · subst v; simp
  have off : ¬(u∈pull (A∪C) A ∧ v∈pull (A∪C) A) := by simpa using inside
  change (if u∈pull (A∪C) A ∧ v∈pull (A∪C) A then _ else _) ↔
    (if u∈pull (A∪C) A ∧ v∈pull (A∪C) A then _ else _)
  rw [if_neg off,if_neg off]
  rw [decode_adj_bit _ eq,decode_adj_bit _ eq,pairs u v eq inside]

omit [Fintype V] in
theorem pull_sdiff (T R Q : Finset V) : pull T R\pull T Q=pull T (R\Q) := by ext v; simp

omit [Fintype V] in
theorem sum_pull {T R : Finset V} (sub : R⊆T) (f : V→Bit) :
    (∑v∈pull T R,f v.val)=∑v∈R,f v := by
  conv_rhs => rw [←map_pull sub]
  rw [sum_map]
  rfl

end ChildSpec
end
end NearlyEven
