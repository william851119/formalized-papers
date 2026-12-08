import EntropyTuran.Tents.Attach

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {U V : Type*} [LinearOrder U] [Fintype V] [DecidableEq V]
variable {G : Finset (Finset V)} {k : ℕ}

/-- Definition 6.3. The largest partial edge ending at `v` is `bag v`.
Every face with that same last vertex lies in the bag. -/
structure Forest (U : Type*) [LinearOrder U] (k : ℕ) where
  face : Finset U → Prop
  downward : ∀ {E F}, E ⊆ F → face F → face E
  empty_face : face ∅
  size : ∀ {E}, face E → E.card ≤ k
  bag : U → Finset U
  bag_face : ∀ v, face (bag v)
  mem_bag : ∀ v, v ∈ bag v
  ends : ∀ v, ∀ u ∈ bag v, u ≤ v
  largest : ∀ {E v}, face E → v ∈ E → (∀ u ∈ E, u ≤ v) → E ⊆ bag v

private theorem mass_singleton {A : Type*} [Fintype A] [Subsingleton A]
    (Q : Law A) (x : A) : Q.mass x = 1 := by
  have all : (univ : Finset A) = {x} := by ext a; simp [Subsingleton.elim a x]
  simpa [all] using Q.total

omit [DecidableEq V] in
private theorem empty_law (Q R : Law ((∅ : Finset U) → V)) : Q = R :=
  Law.ext_mass fun x => (mass_singleton Q x).trans (mass_singleton R x).symm

omit [DecidableEq V] in
private theorem empty_entropy (Q : Law ((∅ : Finset U) → V)) : nats Q = 0 := by
  simp [nats, mass_singleton, term]

def increment (P : Law (Ordered G k)) (r : ℕ) : ℝ := faceEntropy P r - faceEntropy P (r-1)

/-- The induction underlying Lemma 6.5, on restrictions of the partial forest
to an arbitrary finite subset of its vertices. -/
theorem sample_forest (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (F : Forest U k) (S : Finset U) :
    ∃ R : Law (S → V), (∀ (E : Finset U) (sub : E ⊆ S) (fe : F.face E),
      push R (restrict sub) = faceLaw P E (F.size fe)) ∧
      nats R = ∑ v ∈ S, increment P (S ∩ F.bag v).card := by
  induction S using Finset.strongInductionOn
  case _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · let R := faceLaw P (∅ : Finset U) (F.size F.empty_face)
      refine ⟨R, ?_, by rw [empty_entropy, sum_empty]⟩
      intro E sub fe
      obtain rfl : E = ∅ := subset_empty.mp sub
      exact empty_law ..
    · let v := S.max' ne
      have hv : v ∈ S := max'_mem S ne
      have last (u : U) (mem : u ∈ S) : u ≤ v := le_max' S u mem
      let W := S.erase v
      let B := S ∩ F.bag v
      have vb : v ∈ B := mem_inter.mpr ⟨hv,F.mem_bag _⟩
      have bs : B ⊆ S := inter_subset_left
      have hB : F.face B := F.downward inter_subset_right (F.bag_face v)
      have hD : F.face (B.erase v) := F.downward (erase_subset _ _) hB
      obtain ⟨Q,faces,entropy⟩ := ih W (erase_ssubset hv)
      have agree := (faces (B.erase v) (erase_subset_erase v bs) hD).trans
        (faceLaw_project P symm (erase_subset v B) (F.size hB)).symm
      obtain ⟨R,old,bag,ent⟩ := attach bs v vb Q (faceLaw P B (F.size hB)) agree
      refine ⟨R,?_,?_⟩
      · intro E sub fe
        by_cases here : v ∈ E
        · have inB : E ⊆ B := subset_inter sub (F.largest fe here (fun u hu => last u (sub hu)))
          calc
            _ = push (push R (restrict bs)) (restrict inB) := (push_comp ..).symm
            _ = _ := by rw [bag,faceLaw_project P symm]
        · have inW : E ⊆ W := fun u hu => mem_erase.mpr ⟨fun eq => here (eq ▸ hu),sub hu⟩
          calc
            _ = push (push R (restrict (erase_subset v S))) (restrict inW) := (push_comp ..).symm
            _ = _ := by rw [old,faces _ _ fe]
      · rw [ent,faceLaw_project P symm,nats_faceLaw P symm,nats_faceLaw P symm,entropy]
        have same (u : U) (hu : u ∈ W) : W ∩ F.bag u = S ∩ F.bag u := by
          have hmem := (mem_erase.mp hu).2
          have lt : u < v := lt_of_le_of_ne (last u hmem) (mem_erase.mp hu).1
          ext j
          simp only [W,mem_inter,mem_erase]
          exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => lt.not_ge (e ▸ F.ends u j h.2),h.1⟩,h.2⟩⟩
        have hs := sum_congr (s₁:=W) rfl (fun u hu => congrArg (fun T : Finset U => increment P T.card) (same u hu))
        rw [hs, ←sum_erase_add _ _ hv, card_erase_of_mem vb]
        unfold increment
        dsimp only [W,B]
        ring

end
end EntropyTuran.Tents
