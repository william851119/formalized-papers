import TightJoints.Varieties.Products

namespace TightJoints.Varieties
open Curves Module MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {s d : ℕ}

/-- Successively exchange all the factors of a nonzero composition for
the rank-selected operators on the corresponding varieties. -/
theorem select_all (I : Fin s→Type*) (chosen : ∀ i,I i→End K (Ambient d K))
    (level : ∀ i,I i→ℕ)
    (order : ∀ i j,chosen i j∈operators d K (level i j))
    (p : Point d K) (f : Ambient d K) (O : Fin s→End K (Ambient d K)) (r : Fin s→ℕ)
    (ord : ∀i,O i∈operators d K (r i))
    (live : eval p ((List.ofFn O).prod f)≠0)
    (replace : ∀i (R : End K (Ambient d K)),R∈operators d K ((∑j,r j)-r i) →
      eval p (O i (R f))≠0 → ∃ j,level i j=r i ∧ eval p (chosen i j (R f))≠0) :
    ∃ j : (i : Fin s)→I i,eval p ((List.ofFn (fun i => chosen i (j i))).prod f)≠0 := by
  classical
  have step (S : Finset (Fin s)) : ∃ Q : Fin s→End K (Ambient d K),
      (∀i∈S,∃ j : I i,chosen i j=Q i ∧ level i j=r i) ∧ (∀i∉S,Q i=O i) ∧
      (∀i,Q i∈operators d K (r i)) ∧ eval p ((List.ofFn Q).prod f)≠0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨O,by simp,fun _ _ => rfl,ord,live⟩
    | @insert i S absent ih =>
      obtain ⟨Q,selected,fresh,bounded,nonzero⟩ := ih
      obtain ⟨R,hR,original,update⟩ := factor_at Q r bounded i
      rw [original,fresh i absent] at nonzero
      obtain ⟨j,hj,newLive⟩ := replace i R hR nonzero
      let H := Function.update Q i (chosen i j)
      have he : chosen i j∈operators d K (r i) := hj ▸ order i j
      refine ⟨H,?_,?_,?_,?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl|h
        · exact ⟨j,by simp [H],hj⟩
        · have ne : t≠i := fun eq => absent (eq ▸ h)
          rw [show H t=Q t from Function.update_of_ne ne ..]
          exact selected t h
      · intro t ht
        have ne : t≠i := fun eq => ht (mem_insert.mpr (Or.inl eq))
        exact (Function.update_of_ne ne ..).trans (fresh t fun h => ht (mem_insert_of_mem h))
      · intro t
        by_cases eq : t=i
        · subst t; simpa [H] using he
        · simpa [H,eq] using bounded t
      · change eval p ((List.ofFn (Function.update Q i (chosen i j))).prod f)≠0
        rw [update _ he]; exact newLive
  obtain ⟨Q,sel,_,_,nonzero⟩ := step univ
  choose j eq _ using fun i => sel i (mem_univ i)
  exact ⟨j,(funext eq) ▸ nonzero⟩

end
end TightJoints.Varieties
