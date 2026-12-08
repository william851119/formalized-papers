import EntropyTuran.TreeLeaf

namespace EntropyTuran.Tree
open CliquePowers.Entropy Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
  (G : SimpleGraph V) (μ : Law (V×V)) (symm : push μ Prod.swap=μ)
  (edges : ∀z,0<μ.mass z→G.Adj z.1 z.2)

include symm edges

/-- Choose a label for a one-vertex tree, and attach leaves conditionally and
independently at their unique parent. The resulting law is supported on maps
preserving every edge of the tree. -/
theorem sample_tree {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W) (ht : T.IsTree) :
    ∃ R : Law (W→V),Sampling G T μ R := by
  haveI : Nonempty W := ht.connected.nonempty
  rcases subsingleton_or_nontrivial W with trivial|nontriv
  · let j := Classical.arbitrary W
    let f (v : V) (_ : W) := v
    have inj : Function.Injective f := fun _ _ h=>congrFun h j
    refine ⟨push (push μ Prod.fst) f,⟨?_,?_,?_⟩⟩
    · intro w; rw [push_comp]; apply Law.ext_mass; intro v; simp [f,push_mass,Function.comp_def]
    · intro _ _ v w adj
      exact (adj.ne (Subsingleton.elim v w)).elim
    · letI : Unique W := uniqueOfSubsingleton j
      rw [nats_push_inj _ _ inj,Fintype.card_unique]; simp
  · obtain ⟨a,degree⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨b,adj,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp degree
    let parent : ({a}ᶜ : Set W) := ⟨b,adj.ne.symm⟩
    have child : (T.induce {a}ᶜ).IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one degree,
      ht.isAcyclic.induce _⟩
    obtain ⟨Q,sample⟩ := sample_tree (T.induce {a}ᶜ) child
    exact sample_leaf G T μ symm edges a parent unique Q sample
termination_by Fintype.card W
decreasing_by
  rw [Fintype.card_compl_set,Set.card_singleton]
  have pos := Fintype.card_pos (α:=W)
  omega

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The entropy of the tree sample is bounded by the logarithm of the
number of homomorphisms. This count includes maps with repeated vertices. -/
theorem tree_hom_entropy (T : SimpleGraph W) (ht : T.IsTree) :
    0<Nat.card (T →g G) ∧
    nats (push μ Prod.fst)+(Fintype.card W-1:ℕ)*given μ Prod.snd Prod.fst ≤ log (Nat.card (T →g G)) := by
  obtain ⟨Q,sample⟩ := sample_tree G μ symm edges T ht
  let f (x : ↥(support Q)) : T →g G :=
    ⟨x.val, fun {_ _} => sample.hom x.val ((CliquePowers.Entropy.mem_support ..).mp x.prop) _ _⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg DFunLike.coe eq)
  have card : (support Q).card≤Nat.card (T →g G) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f inj
  refine ⟨(card_pos.mpr (support_nonempty Q)).trans_le card,?_⟩
  rw [←sample.entropy]
  exact (support_bound Q).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty Q))) (Nat.cast_le.mpr card))

end
end EntropyTuran.Tree
