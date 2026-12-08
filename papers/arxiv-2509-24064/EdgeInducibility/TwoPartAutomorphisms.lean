import EdgeInducibility.TwoParts

namespace EdgeInducibility.TwoParts
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {L R : Type*} [Fintype L] [Fintype R]

private def keeps {c : Bool} (f : graph c L R ≃g graph c L R) :=
  (∀a : L,(f (.inl a)).isLeft) ∧ (∀b : R,(f (.inr b)).isRight)

omit [Fintype L] [Fintype R] in
private theorem iso_inj (c : Bool) : Function.Injective
    (fun p : Equiv.Perm L × Equiv.Perm R => iso c p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨d,e⟩ h
  exact Prod.ext (Equiv.ext (fun x => Sum.inl.inj (congrArg (fun g => g (.inl x)) h)))
    (Equiv.ext (fun x => Sum.inr.inj (congrArg (fun g => g (.inr x)) h)))

private theorem of_keeps {c : Bool} (f : graph c L R ≃g graph c L R) (h : keeps f) :
    ∃ p : Equiv.Perm L × Equiv.Perm R, iso c p.1 p.2=f := by
  let l (a : L) := (f (.inl a)).getLeft (h.1 a)
  let r (b : R) := (f (.inr b)).getRight (h.2 b)
  have eql (a : L) : Sum.inl (l a)=f (.inl a) := Sum.inl_getLeft ..
  have eqr (b : R) : Sum.inr (r b)=f (.inr b) := Sum.inr_getRight ..
  have il : Function.Injective l := fun x y eq => Sum.inl.inj (f.injective
    ((eql x).symm.trans ((congrArg Sum.inl eq).trans (eql y))))
  have ir : Function.Injective r := fun x y eq => Sum.inr.inj (f.injective
    ((eqr x).symm.trans ((congrArg Sum.inr eq).trans (eqr y))))
  refine ⟨⟨Equiv.ofBijective l il.bijective_of_finite,Equiv.ofBijective r ir.bijective_of_finite⟩,?_⟩
  apply RelIso.ext
  rintro (x|y)
  · exact eql x
  · exact eqr y

/-- The degrees distinguish the two sides of a split graph and of a star
with at least two leaves. Every automorphism then independently permutes them. -/
theorem aut_degrees (c : Bool)
    (ne : (if c then Fintype.card L-1 else 0)+Fintype.card R ≠ Fintype.card L) :
    aut (graph c L R)=(Fintype.card L).factorial*(Fintype.card R).factorial := by
  have keepsAll (f : graph c L R ≃g graph c L R) : keeps f := by
    constructor
    · intro x
      cases eq : f (.inl x) with
      | inl _ => rfl
      | inr y => have d := f.degree_eq (.inl x); rw [eq,degree_right,degree_left] at d; exact (ne d.symm).elim
    · intro x
      cases eq : f (.inr x) with
      | inr _ => rfl
      | inl y => have d := f.degree_eq (.inr x); rw [eq,degree_left,degree_right] at d; exact (ne d).elim
  let equiv := Equiv.ofBijective _ ⟨iso_inj (L:=L) (R:=R) c, fun f => of_keeps f (keepsAll f)⟩
  simpa only [aut,Fintype.card_prod,Fintype.card_perm] using (Fintype.card_congr equiv).symm

omit [Fintype L] [Fintype R] in
private theorem color {a b : L ⊕ R} :
    (graph false L R).Adj a b ↔ a.isLeft≠b.isLeft := by cases a <;> cases b <;> simp [graph]

/-- The two equal sides of a complete bipartite graph can also be interchanged. -/
theorem aut_balanced [Nonempty L] :
    aut (graph false L L)=2*((Fintype.card L).factorial*(Fintype.card L).factorial) := by
  let K := graph false L L
  let E := Equiv.Perm L × Equiv.Perm L
  let make (p : Bool × E) : K ≃g K :=
    if p.1 then (iso false p.2.1 p.2.2).trans flip else iso false p.2.1 p.2.2
  let z := Classical.choice (inferInstance : Nonempty L)
  have inj : Function.Injective make := by
    rintro ⟨b,p⟩ ⟨c,q⟩ eq
    have h := congrArg (fun f : K ≃g K => f (.inl z)) eq
    cases b <;> cases c
    · exact Prod.ext rfl (iso_inj false eq)
    · change Sum.inl (p.1 z)=Sum.inr (q.1 z) at h
      contradiction
    · change Sum.inr (p.1 z)=Sum.inl (q.1 z) at h
      contradiction
    · apply congrArg (Prod.mk true)
      apply iso_inj false
      apply RelIso.ext; intro v
      exact flip.injective (congrArg (fun f : K ≃g K => f v) eq)
  have surj : Function.Surjective make := by
    intro f
    have same (v : L ⊕ L) : (f (.inl z)).isLeft ≠ (f v).isLeft ↔ true ≠ v.isLeft :=
      color.symm.trans (f.map_rel_iff.trans color)
    cases start : (f (.inl z)).isLeft with
    | true =>
      have h : keeps f := by
        constructor <;> intro v
        · have h := same (.inl v); simpa [start] using h
        · have h := same (.inr v); cases eq : f (.inr v) <;> simp_all
      obtain ⟨p,hp⟩ := of_keeps f h
      exact ⟨(false,p),hp⟩
    | false =>
      have h : keeps (f.trans flip) := by
        constructor <;> intro v
        · have h := same (.inl v); cases eq : f (.inl v) <;> simp_all [RelIso.trans_apply,flip]
        · have h := same (.inr v); cases eq : f (.inr v) <;> simp_all [RelIso.trans_apply,flip]
      obtain ⟨p,hp⟩ := of_keeps (f.trans flip) h
      refine ⟨(true,p),?_⟩
      apply RelIso.ext
      intro v
      change flip (iso false p.1 p.2 v)=f v
      rw [hp]
      change (f v).swap.swap=f v
      cases f v <;> rfl
  simpa only [aut,Fintype.card_prod,Fintype.card_perm,Fintype.card_bool,E,K] using
    (Fintype.card_congr (Equiv.ofBijective make ⟨inj,surj⟩)).symm

end
end EdgeInducibility.TwoParts
