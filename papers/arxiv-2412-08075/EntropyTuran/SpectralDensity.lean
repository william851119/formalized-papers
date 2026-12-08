import EntropyTuran.Extremal.Main
import EntropyTuran.SpectralTuran
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace EntropyTuran
open CliquePowers CliquePowers.Entropy Finset Filter SimpleGraph Spectral
open scoped Classical Topology
noncomputable section

/-- Corollary 5.6, with the Turán density of the forbidden family defined
as the limit of the normalized extremal numbers. -/
theorem corollary5_6 (F : Extremal.Family) {k : ℕ} (i : Fin k)
    (uniform : ∀n A,F n A→Uniform A k) :
    Extremal.turanDensity F k=sSup (scoreValues i (Extremal.allowed F k)) :=
  Spectral.corollary5_6 i _ (Extremal.theorem1_5 F k uniform)

namespace GraphFamily
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private def edges (G : SimpleGraph V) : Finset (Finset V) := G.cliqueFinset 2

private theorem uniform (G : SimpleGraph V) : Uniform (edges G) 2 :=
  fun _ h=>(mem_cliqueFinset_iff.mp h).card_eq

private theorem pair_mem (G : SimpleGraph V) (a b : V) :
    {a,b}∈edges G ↔ G.Adj a b := by
  constructor
  · intro mem
    have h := mem_cliqueFinset_iff.mp mem
    have ne : a≠b := by intro eq; simpa [eq] using h.card_eq
    exact h.isClique (by simp) (by simp) ne
  · intro adj
    exact mem_cliqueFinset_iff.mpr ⟨by simpa only [coe_insert,coe_singleton,isClique_pair] using
      (fun _ : a≠b=>adj),card_pair adj.ne⟩

private def fromEdges (A : Finset (Finset V)) : SimpleGraph V where
  Adj a b := a≠b ∧ ({a,b} : Finset V)∈A
  symm := ⟨fun a b h=>⟨h.1.symm,by simpa only [pair_comm b a] using h.2⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

private theorem recover {A : Finset (Finset V)} (h : Uniform A 2) : edges (fromEdges A)=A := by
  ext S
  constructor
  · intro mem
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp ((uniform _) S mem)
    exact ((pair_mem _ a b).mp mem).2
  · intro mem
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (h S mem)
    exact (pair_mem _ a b).mpr ⟨ne,mem⟩

private theorem hom_iff (D : SimpleGraph U) (G : SimpleGraph V) :
    Extremal.Hom (edges D) (edges G) ↔ Nonempty (D →g G) := by
  constructor
  · rintro ⟨f,ef⟩
    refine ⟨⟨f,fun {a b} adj=>(pair_mem G (f a) (f b)).mp ?_⟩⟩
    simpa only [image_insert,image_singleton] using ef _ ((pair_mem D a b).mpr adj)
  · rintro ⟨f⟩
    refine ⟨f,fun S mem=>?_⟩
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp ((uniform D) S mem)
    rw [image_insert,image_singleton]
    exact (pair_mem G (f a) (f b)).mpr (f.map_rel' ((pair_mem D a b).mp mem))

private inductive forbidden (m : ℕ) : Extremal.Family where
  | only : forbidden m m (edges (⊤ : SimpleGraph (Fin m)))

private theorem forbidden_uniform (m : ℕ) : ∀n A,forbidden m n A→Uniform A 2 := by
  intro n A h
  cases h
  exact uniform _

private theorem homFree (m : ℕ) (G : SimpleGraph V) :
    Extremal.HomFree (forbidden m) (edges G) ↔ G.CliqueFree m := by
  rw [cliqueFree_iff_no_hom]
  constructor
  · intro h hom
    exact h m _ .only ((hom_iff _ _).mpr hom)
  · rintro no n _ pat hom
    cases pat
    exact no ((hom_iff _ _).mp hom)

private theorem free (m : ℕ) (G : SimpleGraph V) :
    Extremal.Free (forbidden m) (edges G) ↔ G.CliqueFree m := by
  constructor
  · intro h
    rw [cliqueFree_iff_no_hom]
    rintro ⟨f⟩
    apply h m _ .only
    refine ⟨⟨f,f.injective_of_top_hom⟩,fun S mem=>?_⟩
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp ((uniform _) S mem)
    rw [image_insert,image_singleton]
    exact (pair_mem G (f a) (f b)).mpr (f.map_rel' ((pair_mem _ a b).mp mem))
  · exact fun h=>((homFree _ _).mpr h).free

private theorem card_graph (G : SimpleGraph V) : (edges G).card=G.edgeFinset.card := by
  let d : {z : V×V // G.Adj z.1 z.2} ≃ G.Dart :=
    ⟨fun z=>⟨z.val,z.prop⟩,fun z=>⟨z.toProd,z.adj⟩,fun _=>rfl,fun _=>rfl⟩
  have eq := (Fintype.card_congr ((graphPairs G).trans d)).trans G.dart_card_eq_twice_card_edges
  change Fintype.card (Ordered (edges G) 2)=2*G.edgeFinset.card at eq
  rw [Ordered.card (uniform G)] at eq
  norm_num at eq
  omega

private theorem extremal_eq (n m : ℕ) : Extremal.extremalNumber (forbidden m) 2 n =
    SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin m)) := by
  let D := (⊤ : SimpleGraph (Fin m))
  have fc (G : SimpleGraph (Fin n)) : D.Free G ↔ G.CliqueFree m := by
    simpa [D] using (cliqueFree_iff_top_free (G:=G) (β:=Fin m)).symm
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨un,fr⟩ := mem_filter.mp hA
    let G := fromEdges A
    have eq : edges G=A := recover (Extremal.mem_allGraphs.mp un)
    rw [←eq] at fr ⊢
    simpa only [card_graph,Fintype.card_fin] using
      SimpleGraph.card_edgeFinset_le_extremalNumber ((fc G).mpr ((free m G).mp fr))
  · rw [←Fintype.card_fin n,SimpleGraph.extremalNumber_le_iff]
    intro G _ fr
    have bound := Extremal.card_le_extremal (uniform G) ((free m G).mpr ((fc G).mp fr))
    rw [card_graph] at bound
    convert bound using 1
    · congr 1; ext e; simp
    · simp

theorem density_eq (m : ℕ) : SimpleGraph.turanDensity (⊤ : SimpleGraph (Fin m))=sSup (graphValues m) := by
  have equal : Extremal.turanDensity (forbidden m) 2=SimpleGraph.turanDensity (⊤ : SimpleGraph (Fin m)) := by
    unfold Extremal.turanDensity
    have counts : Extremal.extremalDensity (forbidden m) 2 =
        fun n=>(SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin m)):ℝ)/n.choose 2 := by
      funext n; rw [Extremal.extremalDensity,extremal_eq]
    rw [counts]
    exact (SimpleGraph.tendsto_turanDensity (⊤ : SimpleGraph (Fin m))).liminf_eq
  rw [←equal,Extremal.theorem1_5 _ _ (forbidden_uniform m)]
  apply congrArg sSup
  ext y
  constructor
  · rintro (rfl|⟨n,A,⟨un,fr⟩,rfl⟩)
    · exact Or.inl rfl
    let G := fromEdges A
    have eq : edges G=A := recover un
    rw [←eq] at fr ⊢
    exact Or.inr ⟨n,G,(cliqueFree_iff_no_hom _ _).mp ((homFree m G).mp fr),rfl⟩
  · rintro (rfl|⟨n,G,no,rfl⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨n,edges G,⟨uniform G,(homFree m G).mpr ((cliqueFree_iff_no_hom _ _).mpr no)⟩,rfl⟩

end GraphFamily

/-- Corollary 5.7. The ordinary clique Turán density equals its claimed
value precisely when every symmetric random edge obeys the entropy inequality. -/
theorem corollary5_7 {r : ℕ} (hr : 0<r) :
    (∀(n : ℕ) (G : SimpleGraph (Fin n)),G.CliqueFree (r+1) →
      ∀P : Law (Edge (G.cliqueFinset 2) 2),Symmetric P → Real.exp (logScore 1 0 P)≤1-1/(r:ℝ)) ↔
    SimpleGraph.turanDensity (⊤ : SimpleGraph (Fin (r+1)))=1-1/(r:ℝ) :=
  corollary5_7_density hr (GraphFamily.density_eq _)

end
end EntropyTuran
