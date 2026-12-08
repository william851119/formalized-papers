import BrownErdosSos.NibbleFactors

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*}

def agrees (U A B : Finset X) := ∀e∈U,e∈A↔e∈B
theorem agrees_mono {U V A B : Finset X} (same : agrees V A B) (sub : U⊆V) : agrees U A B :=
  fun x h=>same x (sub h)

theorem Factors.ready_local (H : Factors X I) (i : I) (e : X) {A B : Finset X}
    (same : agrees (H.scope i) A B) : H.ready i e A ↔ H.ready i e B := by
  unfold Factors.ready
  cases H.resource i
  · simp; apply not_congr
    constructor <;> intro sub x hx
    · exact (same x (mem_erase.mp hx).2).mp (sub hx)
    · exact (same x (mem_erase.mp hx).2).mpr (sub hx)
  · simp only [if_true,Finset.disjoint_left]
    constructor <;> intro dis x hx h
    · exact dis hx ((same x (mem_erase.mp hx).2).mpr h)
    · exact dis hx ((same x (mem_erase.mp hx).2).mp h)

theorem Factors.step_local (H : Factors X I) {U A B C A' B' C' : Finset X}
    (a : agrees (H.halo U) A A') (b : agrees (H.halo U) B B') (c : agrees U C C') :
    agrees U (H.step A B C) (H.step A' B' C') := by
  intro e he
  have eh := H.self_halo U he
  rw [H.mem_step,H.mem_step,a _ eh,b _ eh,c _ he]
  have valid : H.protect e (A∪B) ↔ H.protect e (A'∪B') := by
    refine forall_congr' (fun i=>forall_congr' (fun hi=>forall_congr' (fun hit=>H.ready_local i e ?_)))
    intro x hx
    have inH := H.scope_halo he hi hit hx
    simp only [mem_union,a x inH,b x inH]
  rw [valid]

/-- At most one new factor can transmit information during a simultaneous round. -/
theorem Factors.run_local (H : Factors X I) (q : ℕ) (U : Finset X) (B C B' C' : ℕ→Finset X)
    (b : ∀s<q,agrees (H.ball q U) (B s) (B' s)) (c : ∀s<q,agrees (H.ball q U) (C s) (C' s)) :
    agrees U (H.run B C q) (H.run B' C' q) := by
  induction q generalizing U with
  | zero => exact fun _ _=>Iff.rfl
  | succ q ih =>
    apply H.step_local
    · exact ih (H.halo U) (fun s hs=>b s (by omega)) (fun s hs=>c s (by omega))
    · exact agrees_mono (b q (by omega)) (H.self_ball q (H.halo U))
    · exact agrees_mono (c q (by omega)) ((H.self_halo U).trans (H.self_ball q (H.halo U)))

/-- When a label never bids, any conflict containing it can be dropped. Resource
factors remain active on their other labels. The independent damping coins are fixed. -/
def Factors.cut (H : Factors X I) (r : X) : Factors X I where
  edges := H.edges.erase r
  factors := H.factors.filter (fun i=>H.resource i=true ∨ r∉H.scope i)
  resource := H.resource
  scope i := (H.scope i).erase r

theorem Factors.cut_protect (H : Factors X I) (r e : X) (ne : e≠r) (U : Finset X) :
    H.protect e (U.erase r) ↔ (H.cut r).protect e U := by
  have both (i : I) (surv : H.resource i=true ∨ r∉H.scope i) :
      H.ready i e (U.erase r) ↔ (H.cut r).ready i e U := by
    cases h : H.resource i
    · have hr : r∉H.scope i := surv.resolve_left (by simp [h])
      simp only [ready,cut,h,Bool.false_eq_true,if_false,erase_eq_of_notMem hr]
      apply not_congr
      constructor
      · exact fun z=>z.trans (erase_subset ..)
      · intro z x hx
        exact mem_erase.mpr ⟨fun eq=>hr (eq ▸ (mem_erase.mp hx).2),z hx⟩
    · simp only [ready,cut,h,if_true,Finset.disjoint_left,mem_erase]
      grind
  constructor
  · intro ok i hi hi'
    obtain ⟨present,surv⟩ := mem_filter.mp hi
    exact (both i surv).mp (ok i present (mem_erase.mp hi').2)
  · intro ok i hi hit
    by_cases surv : H.resource i=true ∨ r∉H.scope i
    · exact (both i surv).mpr (ok i (mem_filter.mpr ⟨hi,surv⟩) (mem_erase.mpr ⟨ne,hit⟩))
    · have mode : H.resource i=false := by cases h : H.resource i <;> simp_all
      have hr : r∈H.scope i := by grind
      simp only [ready,mode,Bool.false_eq_true,if_false]
      intro z
      exact (notMem_erase r U) (z (mem_erase.mpr ⟨ne.symm,hr⟩))

theorem Factors.run_cut (H : Factors X I) (r : X) (B C : ℕ→Finset X) (q : ℕ) :
    H.run (fun s=>(B s).erase r) C q=(H.cut r).run B C q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    let A := (H.cut r).run B C q
    have absent : r∉A := by
      intro hit
      obtain ⟨s,_,hs⟩ := H.proposal_needed (fun s=>(B s).erase r) C q r (ih ▸ hit)
      exact (notMem_erase r (B s)) hs
    have union_eq : A∪(B q).erase r=(A∪B q).erase r := by ext x; simp only [mem_union,mem_erase]; grind
    simp only [run,ih]
    change H.step A ((B q).erase r) (C q)=(H.cut r).step A (B q) (C q)
    ext e
    by_cases eq : e=r
    · subst e; simp [mem_step,cut,absent]
    · simp only [mem_step,mem_erase,cut,union_eq]
      rw [H.cut_protect r e eq]
      simp [eq,cut]

end
end BrownErdosSos.Nibble
