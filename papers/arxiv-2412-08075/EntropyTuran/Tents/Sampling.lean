import EntropyTuran.Tents.Profile

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real Function
open scoped Classical
noncomputable section
variable {U V : Type*} [LinearOrder U] [Fintype U] [Fintype V] [DecidableEq V]
variable {G : Finset (Finset V)} {k : ℕ}

/-- A partial-graph homomorphism is injective on each face, whose image lies in a host edge. -/
def PartialHom (face : Finset U → Prop) (G : Finset (Finset V)) (z : U → V) : Prop :=
  ∀ E, face E → Set.InjOn z E ∧ ∃ e ∈ G, E.image z ⊆ e

/-- Definition 6.3's forest sequence. -/
def Forest.sequence (F : Forest U k) (r : ℕ) := (univ.filter (fun v => (F.bag v).card = r)).card

private theorem group_factors (P : Law (Ordered G k)) (F : Forest U k) :
    (∏ i ∈ Icc 1 k, ratio P (k+1-i) ^ F.sequence i) =
      ∏ v : U, ratio P (k+1-(F.bag v).card) := by
  have mem (v : U) : (F.bag v).card ∈ Icc 1 k :=
    mem_Icc.mpr ⟨card_pos.mpr ⟨v,F.mem_bag v⟩,F.size (F.bag_face v)⟩
  simpa [Forest.sequence,mem] using prod_fiberwise_eq_prod_filter' (univ : Finset U)
    (Icc 1 k) (fun v => (F.bag v).card) (fun i => ratio P (k+1-i))

theorem partialHom_of_marginals (P : Law (Ordered G k)) (R : Law (U → V)) (F : Forest U k)
    (faces : ∀ (E : Finset U) (fe : F.face E), push R (fun z (i : E) => z i) =
      faceLaw P E (F.size fe)) {z : U → V} (pos : 0 < R.mass z) : PartialHom F.face G z := by
  intro E fe
  have h := push_mass_pos_of R (fun z (i : E) => z i) pos
  rw [faces E fe] at h
  obtain ⟨e,eq,_⟩ := (push_mass_pos_iff P _ _).mp h
  have id (i : E) : Ordered.tuple e (faceEmbedding E (F.size fe) i) = z i := congrFun eq i
  constructor
  · intro a ha b hb ab
    have h' : faceEmbedding E (F.size fe) ⟨a,ha⟩ = faceEmbedding E (F.size fe) ⟨b,hb⟩ :=
      Ordered.tuple_injective e ((id ⟨a,ha⟩).trans (ab.trans (id ⟨b,hb⟩).symm))
    exact congrArg Subtype.val ((faceEmbedding E _).injective h')
  · refine ⟨e.1.val,e.1.prop,?_⟩
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    rw [←id ⟨a,ha⟩]
    exact (e.2 _).prop

theorem sample_all (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (F : Forest U k) :
    ∃ R : Law (U → V), (∀ z, 0 < R.mass z → PartialHom F.face G z) ∧
      (∀ (E : Finset U) (fe : F.face E), push R (fun z (i : E) => z i) =
        faceLaw P E (F.size fe)) ∧
      nats R = ∑ v, increment P (F.bag v).card := by
  obtain ⟨Q,subfaces,ent⟩ := sample_forest P symm F univ
  let ev (z : ↥(univ : Finset U) → V) (v : U) := z ⟨v,mem_univ _⟩
  let R := push Q ev
  have faces (E : Finset U) (fe : F.face E) :
      push R (fun z (i : E) => z i) = faceLaw P E (F.size fe) := by
    change push (push Q ev) _ = _
    rw [push_comp]
    exact subfaces E (subset_univ _) fe
  refine ⟨R,fun _ h => partialHom_of_marginals P R F faces h,faces,?_⟩
  have inj : Injective ev := by
    intro x y h; exact funext (fun i => congrFun h i.val)
  change nats (push Q ev) = _
  rw [nats_push_inj _ _ inj, ent]; simp only [univ_inter]

/-- Lemma 6.5. Sampling on the ordered partial forest preserves the law on
every partial edge, and the positive-mass assignments are homomorphisms. -/
theorem lemma6_5 (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (F : Forest U k) :
    ∃ R : Law (U → V), (∀ z, 0 < R.mass z → PartialHom F.face G z) ∧
      (∀ (E : Finset U) (fe : F.face E), push R (fun z (i : E) => z i) =
        faceLaw P E (F.size fe)) ∧
      nats R = (Fintype.card U : ℝ) * faceEntropy P 1 +
        log (∏ i ∈ Icc 1 k, ratio P (k+1-i) ^ F.sequence i) := by
  obtain ⟨R,hom,faces,ent⟩ := sample_all P symm F
  refine ⟨R,hom,faces,?_⟩
  rw [ent, group_factors, log_prod (fun v _ => (ratio_positive P _).ne')]
  simp only [ratio,log_exp]
  have index (v : U) : k+1-(k+1-(F.bag v).card)=(F.bag v).card := by
    have := F.size (F.bag_face v)
    omega
  simp only [index,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

end
end EntropyTuran.Tents
