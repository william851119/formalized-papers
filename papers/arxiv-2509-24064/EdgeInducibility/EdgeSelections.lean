import EdgeInducibility.CopyCounting
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

/-- The vertex set recovered from a selection of edges. -/
def ends (A : Finset (Sym2 V)) : Finset V := A.biUnion Sym2.toFinset

omit [Fintype V] in
theorem mem_ends (v : V) (A : Finset (Sym2 V)) : v∈ends A ↔ ∃ e∈A,v∈e := by
  simp [ends]

/-- Spanning selections of t edges. On 2t vertices these are exactly perfect matchings. -/
def spanningSelections (G : SimpleGraph V) (t : ℕ) : Finset (Finset (Sym2 V)) :=
  (G.edgeFinset.powersetCard t).filter (fun A => ends A=univ)

theorem mem_spanningSelections {G : SimpleGraph V} {t : ℕ} {A : Finset (Sym2 V)} :
    A∈spanningSelections G t ↔ A⊆G.edgeFinset ∧ A.card=t ∧ ends A=univ := by
  simp [spanningSelections,and_assoc]

private def copyEmbedding (G : SimpleGraph V) (H : SimpleGraph W) (S : copySets G H) : G ↪g H :=
  ((imageFiber G H S.val).symm ((mem_copySets ..).mp S.prop).some).val

private theorem chosen_image (G : SimpleGraph V) (H : SimpleGraph W) (S : copySets G H) :
    imageSet G H (copyEmbedding G H S)=S.val :=
  ((imageFiber G H S.val).symm ((mem_copySets ..).mp S.prop).some).prop

omit [Fintype V] [Fintype W] in
private theorem ends_map (f : V ↪ W) (A : Finset (Sym2 V)) :
    ends (A.map f.sym2Map)=(ends A).map f := by
  ext w
  constructor
  · intro h
    obtain ⟨e,he,hw⟩ := (mem_ends ..).mp h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    obtain ⟨v,hv,rfl⟩ := Sym2.mem_map.mp hw
    exact mem_map.mpr ⟨v,(mem_ends ..).mpr ⟨a,ha,hv⟩,rfl⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    obtain ⟨a,ha,hv⟩ := (mem_ends ..).mp hv
    exact (mem_ends ..).mpr ⟨f.sym2Map a,mem_map.mpr ⟨a,ha,rfl⟩,Sym2.mem_map.mpr ⟨v,hv,rfl⟩⟩

/-- Claim 5.2's double count, with any fixed number of spanning edges. -/
theorem spanning_count (G : SimpleGraph V) (H : SimpleGraph W) (t : ℕ) :
    copies G H*(spanningSelections G t).card ≤ H.edgeFinset.card.choose t := by
  let encode (z : copySets G H × spanningSelections G t) :
      H.edgeFinset.powersetCard t := by
    let f := copyEmbedding G H z.1
    refine ⟨z.2.val.map f.toEmbedding.sym2Map, mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro edge h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact H.mem_edgeFinset.mpr (f.map_mem_edgeSet_iff.mpr (G.mem_edgeFinset.mp
        ((mem_spanningSelections.mp z.2.prop).1 ha)))
    · simpa using (mem_spanningSelections.mp z.2.prop).2.1
  have recover (z : copySets G H × spanningSelections G t) : ends (encode z).val=z.1.val := by
    dsimp only [encode]
    rw [ends_map,(mem_spanningSelections.mp z.2.prop).2.2]
    exact chosen_image G H z.1
  have inj : Function.Injective encode := by
    rintro ⟨S,A⟩ ⟨T,B⟩ eq
    have same : S=T := Subtype.ext ((recover (S,A)).symm.trans
      ((congrArg ends (congrArg Subtype.val eq)).trans (recover (T,B))))
    subst T
    have h := congrArg Subtype.val eq
    change A.val.map _=B.val.map _ at h
    exact Prod.ext rfl (Subtype.ext (Finset.map_injective _ h))
  simpa only [Fintype.card_prod,Fintype.card_coe,card_powersetCard,copies] using
    Fintype.card_le_of_injective encode inj

theorem spanning_extremum (G : SimpleGraph V) (t m : ℕ) :
    (spanningSelections G t).card * edgeExtremum G m ≤ m.choose t := by
  by_cases zero : (spanningSelections G t).card=0
  · simp [zero]
  have pos := Nat.pos_of_ne_zero zero
  rw [Nat.mul_comm,←Nat.le_div_iff_mul_le pos]
  apply csSup_le'
  rintro x ⟨n,H,edges,rfl⟩
  apply (Nat.le_div_iff_mul_le pos).mpr
  simpa [edges] using spanning_count G H t

/-- Edge sets meeting each vertex exactly once. -/
def perfectMatchings (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (fun A => ∀ v : V, (A.filter (v∈·)).card=1)

theorem perfect_spans (G : SimpleGraph V) :
    perfectMatchings G ⊆ spanningSelections G (Fintype.card V/2) := by
  intro A h
  obtain ⟨sub,one⟩ := mem_filter.mp h
  have sub := mem_powerset.mp sub
  have two (e : Sym2 V) (he : e∈A) :
      (univ.bipartiteBelow (fun v : V => fun a : Sym2 V => v∈a) e).card=2 := by
    have eq : univ.bipartiteBelow (fun v : V => fun a : Sym2 V => v∈a) e=e.toFinset := by
      ext; simp
    rw [eq]
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (sub he)))
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r:=fun v : V => fun e : Sym2 V => v∈e) (s:=univ) (t:=A)
  simp only [bipartiteAbove,one,sum_const,card_univ,smul_eq_mul,mul_one] at count
  rw [sum_congr rfl two] at count
  simp only [sum_const,smul_eq_mul] at count
  refine mem_spanningSelections.mpr ⟨sub,by omega,eq_univ_of_forall ?_⟩
  intro v
  obtain ⟨e,he⟩ := card_pos.mp ((one v).symm ▸ Nat.zero_lt_one)
  exact (mem_ends ..).mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩

/-- Claim 5.2. The multiplicative form also covers a pattern with no perfect matching. -/
theorem claim5_2 (G : SimpleGraph V) (m : ℕ) :
    (perfectMatchings G).card * edgeExtremum G m ≤ m.choose (Fintype.card V/2) :=
  (Nat.mul_le_mul_right _ (card_le_card (perfect_spans G))).trans (spanning_extremum G _ m)

end
end EdgeInducibility
