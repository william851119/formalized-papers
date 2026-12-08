import EdgeInducibility.TwoParts
import EdgeInducibility.Fractional

namespace EdgeInducibility.TwoParts
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {L R : Type*} [Fintype L] [Fintype R]

private def cross (a : L) (b : R) : Sym2 (L ⊕ R) := s(.inl a,.inr b)

omit [Fintype L] [Fintype R] in
private theorem cross_eq {a a' : L} {b b' : R} : cross a b=cross a' b' ↔ a=a' ∧ b=b' := by
  simp [cross]

private def matchEdges (p : Equiv.Perm L) : Finset (Sym2 (L ⊕ L)) := univ.image (fun a => cross a (p a))

private theorem mem_match (p : Equiv.Perm L) (c : Bool) : matchEdges p∈perfectMatchings (graph c L L) := by
  apply mem_filter.mpr
  constructor
  · apply mem_powerset.mpr
    intro e h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact (graph c L L).mem_edgeFinset.mpr (by trivial)
  · rintro (a|b)
    · have eq : ((matchEdges p).filter (Sum.inl a∈·))={cross a (p a)} := by
        ext e
        constructor
        · intro h
          obtain ⟨eM,ha⟩ := mem_filter.mp h
          obtain ⟨i,_,rfl⟩ := mem_image.mp eM
          have eq : a=i := by simpa [cross] using ha
          simp [eq]
        · intro h
          obtain rfl := mem_singleton.mp h
          exact mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_univ _,rfl⟩,by simp [cross]⟩
      apply Eq.trans _ ((congrArg card eq).trans (card_singleton _))
      congr 1
      ext e; simp
    · have eq : ((matchEdges p).filter (Sum.inr b∈·))={cross (p.symm b) b} := by
        ext e
        constructor
        · intro h
          obtain ⟨eM,hb⟩ := mem_filter.mp h
          obtain ⟨i,_,rfl⟩ := mem_image.mp eM
          have eq : b=p i := by simpa [cross] using hb
          simp [eq]
        · intro h
          obtain rfl := mem_singleton.mp h
          exact mem_filter.mpr ⟨mem_image.mpr ⟨p.symm b,mem_univ _,by simp⟩,by simp [cross]⟩
      apply Eq.trans _ ((congrArg card eq).trans (card_singleton _))
      congr 1
      ext e; simp

theorem matchings_le (c : Bool) :
    (Fintype.card L).factorial ≤ (perfectMatchings (graph c L L)).card := by
  let f (p : Equiv.Perm L) : perfectMatchings (graph c L L) := ⟨matchEdges p,mem_match p c⟩
  have inj : Function.Injective f := by
    intro p q eq
    have E := congrArg Subtype.val eq
    change matchEdges p=matchEdges q at E
    ext a
    have h : cross a (p a)∈matchEdges p := mem_image.mpr ⟨a,mem_univ _,rfl⟩
    rw [E] at h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    obtain ⟨rfl,h⟩ := cross_eq.mp eq
    exact h.symm
  simpa only [Fintype.card_coe,Fintype.card_perm] using Fintype.card_le_of_injective f inj

theorem fractional_balanced (c : Bool) : fractionalNumber (graph c L L)=Fintype.card L := by
  obtain ⟨x,h,eq⟩ := fractional_attained (graph c L L)
  apply le_antisymm
  · rw [←eq,Fintype.sum_sum_type,←sum_add_distrib]
    simpa using sum_le_sum (s:=univ) (fun i _ => h.2 (.inl i) (.inr i) (by trivial))
  · have h : FractionalIndependent (graph c L L) (fun _ => (1/2:ℝ)) :=
      ⟨fun _ => by norm_num,fun _ _ _ => by norm_num⟩
    have bound := fractional_sum_le (graph c L L) _ h
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_sum,Nat.cast_add] at bound
    linarith

theorem balanced_count (c : Bool) (t m : ℕ) :
    t.factorial * edgeExtremum (graph c (Fin t) (Fin t)) m ≤ m.choose t := by
  have low := matchings_le (L:=Fin t) c
  have cap := claim5_2 (graph c (Fin t) (Fin t)) m
  simpa [show (t+t)/2=t by omega] using (Nat.mul_le_mul_right _ low).trans cap

end
end EdgeInducibility.TwoParts
