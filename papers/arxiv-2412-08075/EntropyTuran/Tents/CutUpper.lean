import EntropyTuran.Tents.CutSeparation

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real Function
open scoped Classical
noncomputable section
variable {Ω I B V : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype B] [Fintype V]

/-- Conditional subadditivity with one arbitrary common observation.
This is the entropy estimate used in (7.3). -/
theorem shared_entropy (P : Law Ω) (T : Ω → B) (X : Ω → I → V) :
    nats (push P (fun a => (T a,X a))) ≤ nats (push P T) + ∑ j, given P (fun a => X a j) T := by
  let f (S : Finset I) (a : Ω) := (T a,fun j : S => X a j.val)
  have bound (S : Finset I) : nats (push P (f S)) ≤ nats (push P T) + ∑ j ∈ S, given P (fun a => X a j) T := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty,add_zero]
      apply le_of_eq
      apply nats_fibers
      intro a b
      exact ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e (Subsingleton.elim _ _)⟩
    | @insert j S fresh ih =>
      have step := KKEntropy.given_finer P (fun a => X a j) T (f S) (fun _ _ e => congrArg Prod.fst e)
      have eq := nats_fibers P (fun a => (f S a,X a j)) (f (insert j S)) (by
        intro a b
        simp only [f, Prod.mk.injEq]
        constructor
        · intro e
          refine ⟨e.1.1,?_⟩
          funext h
          rcases mem_insert.mp h.prop with eq | mem
          · simpa only [eq] using e.2
          · exact congrFun e.1.2 ⟨_,mem⟩
        · intro e
          exact ⟨⟨e.1,funext fun h => congrFun e.2 ⟨_,mem_insert_of_mem h.prop⟩⟩,
            congrFun e.2 ⟨_,mem_insert_self _ _⟩⟩)
      change nats (push P (fun a => (f S a,X a j))) - _ ≤ _ at step
      rw [eq] at step
      rw [sum_insert fresh]
      linarith
  have eq := nats_fibers P (fun a => (T a,X a)) (f univ) (by
    intro a b
    simp only [f,Prod.mk.injEq]
    constructor
    · exact fun h => ⟨h.1,funext fun j => congrFun h.2 j.val⟩
    · exact fun h => ⟨h.1,funext fun j => congrFun h.2 ⟨j,mem_univ _⟩⟩)
  exact eq.le.trans (bound univ)

variable [DecidableEq V] {G : Finset (Finset V)} {c N k : ℕ}

def roots (c N : ℕ) := cutSet (univ : Finset (Fin c)) (∅ : Finset (Fin N))
def petal (c : ℕ) {N : ℕ} (m : Fin N) := insert (wing m : CutVertex c N) (roots c N)

theorem roots_card (c N : ℕ) : (roots c N).card = c := by simp [roots,cutSet_card]
theorem wing_not_roots {c N : ℕ} (m : Fin N) : wing m ∉ roots c N := by simp [roots]
theorem petal_card (c : ℕ) {N : ℕ} (m : Fin N) : (petal c m).card = c+1 := by
  rw [petal,card_insert_of_notMem (wing_not_roots m),roots_card]

theorem cut_upper (P : Law (Ordered G k))
    (R : Law (CutVertex c N → V))
    (base : nats (push R (fun z (j : roots c N) => z j)) = faceEntropy P c)
    (edges : ∀ m : Fin N,nats (push R (fun z (j : petal c m) => z j)) = faceEntropy P (c+1)) :
    nats R ≤ faceEntropy P c + (N : ℝ) * increment P (c+1) := by
  let T (z : CutVertex c N → V) := fun j : roots c N => z j
  let X (z : CutVertex c N → V) (m : Fin N) := z (wing m)
  have cap := shared_entropy R T X
  have inj : Injective (fun z => (T z,X z)) := by
    intro z y h
    funext x
    cases x with
    | inl a => exact congrFun (congrArg Prod.fst h) ⟨core a,(core_mem_cut ..).mpr (mem_univ _)⟩
    | inr m => exact congrFun (congrArg Prod.snd h) (OrderDual.ofDual m)
  have one (m) : given R (fun z => X z m) T = increment P (c+1) := by
    have eq := nats_fibers R (fun z => (T z,X z m)) (fun z (j : petal c m) => z j) (by
      intro z y
      constructor
      · intro h
        funext j
        rcases mem_insert.mp j.prop with e | he
        · simpa only [e] using congrArg Prod.snd h
        · exact congrFun (congrArg Prod.fst h) ⟨_,he⟩
      · intro h
        exact Prod.ext (funext (fun j => congrFun h ⟨_,mem_insert_of_mem j.prop⟩))
          (congrFun h ⟨_,mem_insert_self _ _⟩))
    simp only [given,eq,edges,T,base,increment,Nat.add_sub_cancel]
  rw [nats_push_inj _ _ inj] at cap
  simpa only [one,T,base,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using cap

end
end EntropyTuran.Tents
