import EdgeInducibility.LocalPathHost
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum

namespace EdgeInducibility.LocalGraph.PathHost
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

private abbrev Selection (k r : ℕ) := ↥((univ : Finset (Fin k)).powersetCard r)
private def selection {r : ℕ} (S : Selection k r) : Fin r ↪o Fin k :=
  S.val.orderEmbOfFin (mem_powersetCard.mp S.prop).2

private theorem same_selection {r : ℕ} {S T : Selection k r} (h : ∀i,selection S i=selection T i) : S=T := by
  apply Subtype.ext
  have same : univ.image (selection S)=univ.image (selection T) := image_congr fun i _=>h i
  simpa [selection] using same

private theorem same_three {S T : Selection k 3} (h0 : selection S 0=selection T 0)
    (h1 : selection S 1=selection T 1) (h2 : selection S 2=selection T 2) : S=T := by
  apply same_selection
  intro i
  fin_cases i <;> assumption

private theorem same_two {S T : Selection k 2} (h0 : selection S 0=selection T 0)
    (h1 : selection S 1=selection T 1) : S=T := by
  apply same_selection
  intro i
  fin_cases i <;> assumption

private abbrev Shape (k : ℕ) := (Selection k 3) ⊕ ((Selection k 2 × Fin k) ⊕ (Fin k × Fin k × Fin k))
private abbrev Label (k : ℕ) := Shape k × Bool

private def triple : Label k→Host k × Host k × Host k
  | (.inl S,b) => (early (selection S 1) b,early (selection S 0) (!b),early (selection S 2) (!b))
  | (.inr (.inl (S,z)),b) => (early (selection S 1) b,early (selection S 0) (!b),late (!b) z)
  | (.inr (.inr (i,j,z)),b) => (late b j,early i (!b),late (!b) z)

private theorem triple_inj : Function.Injective (triple (k:=k)) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ eq
  rcases a with a | ⟨a,z⟩ | ⟨i,j,z⟩ <;> rcases b with b | ⟨b,w⟩ | ⟨l,m,w⟩ <;>
    simp [triple] at eq ⊢ <;> grind [same_three,same_two]

private theorem triple_wedge (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool) (a : Label k) :
    (enlarge H σ).Wedge (triple a).1 (triple a).2.1 (triple a).2.2 := by
  rcases a with ⟨S|⟨S,z⟩|⟨i,j,l⟩,b⟩
  · exact all_early H σ ((selection S).strictMono (by decide : (0:Fin 3)<1))
      ((selection S).strictMono (by decide : (1:Fin 3)<2)) b
  · exact early_late H σ ((selection S).strictMono (by decide : (0:Fin 2)<1)) b z
  · exact late_middle H σ i j l b

private def wedgeSet {X : Type*} (c u v : X) : Finset X := {c,u,v}

private theorem wedge_mem {X : Type*} [Fintype X] {G : LocalGraph X} {c u v : X} (h : G.Wedge c u v) :
    wedgeSet c u v ∈copySets pathThree G := h.copy

private theorem wedge_same {X : Type*} {G : LocalGraph X} {c u v d x y : X} (h : G.Wedge c u v)
    (h' : G.Wedge d x y) (eq : wedgeSet c u v=wedgeSet d x y) : c=d ∧ u=x ∧ v=y :=
  h.triple_injective h' eq

private def crossSet (a : Label k) := wedgeSet (triple a).1 (triple a).2.1 (triple a).2.2

def branch (b : Bool) : Fin k ↪ Host k := ⟨late b,fun _ _ eq=>congrArg Prod.snd (Sum.inr.inj eq)⟩

def branchIso (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool) (b : Bool)
    (S : Finset (Fin k)) : (H.restrict S).Iso ((enlarge H σ).restrict (S.map (branch b))) := by
  let f : S→S.map (branch b) := fun x=>⟨late b x.val,mem_map_of_mem _ x.prop⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext ((branch b).injective (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact ⟨⟨x,hx⟩,rfl⟩
  refine ⟨Equiv.ofBijective f bij,fun x=>(σ (late b x.val)).symm,?_⟩
  intro x y i j
  simp [restrict,clone,enlarge,substitute,part,index,f]

theorem branch_iff (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool) (b : Bool)
    (S : Finset (Fin k)) : S.map (branch b) ∈copySets pathThree (enlarge H σ) ↔ S∈copySets pathThree H := by
  simp only [mem_copySets]
  exact ⟨fun ⟨e⟩=>⟨e.trans (branchIso H σ b S).symm⟩,fun ⟨e⟩=>⟨e.trans (branchIso H σ b S)⟩⟩

theorem disjoint_branches (H : LocalGraph (Fin k)) (b c : Bool) (S T : copySets pathThree H)
    (eq : S.val.map (branch b) = T.val.map (branch c)) : b=c ∧ S=T := by
  have ne : S.val.Nonempty := by
    obtain ⟨u,v,w,h,_⟩ := wedge_of_copy S.prop
    rw [h]
    exact ⟨u,by simp⟩
  obtain ⟨v,hv⟩ := ne
  have common : late b v∈T.val.map (branch c) := eq ▸ (mem_map_of_mem _ hv)
  obtain ⟨_,_,he⟩ := mem_map.mp common
  have tags : c=b := congrArg Prod.fst (Sum.inr.inj he)
  subst c
  exact ⟨rfl,Subtype.ext (map_injective _ eq)⟩

/-- At least this many copies survive in the 4k-vertex graph. The three terms
count all-early paths, paths with one late endpoint, and paths with a late
middle. Both late classes also retain all their internal induced paths. -/
theorem four_class_count (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool) :
    2*(k.choose 3 + k.choose 2*k + k^3) + 2*copies pathThree H ≤ copies pathThree (enlarge H σ) := by
  let put : Label k ⊕ (Bool × copySets pathThree H) → copySets pathThree (enlarge H σ) := Sum.elim
    (fun a=>⟨crossSet a,wedge_mem (triple_wedge H σ a)⟩)
    (fun a=>⟨a.2.val.map (branch a.1),(branch_iff H σ _ _).mpr a.2.prop⟩)
  have diff (a : Label k) (b : Bool) (S : Finset (Fin k)) : crossSet a≠S.map (branch b) := by
    intro eq
    have mem : (triple a).2.1∈S.map (branch b) := eq ▸ (by simp [crossSet,wedgeSet] : (triple a).2.1∈crossSet a)
    obtain ⟨x,_,h⟩ := mem_map.mp mem
    rcases a with ⟨A|⟨A,z⟩|⟨i,j,l⟩,p⟩ <;> cases h
  have inj : Function.Injective put := by
    rintro (a|⟨p,S⟩) (b|⟨q,T⟩) eq <;> have h := congrArg Subtype.val eq
    · apply congrArg Sum.inl
      apply triple_inj
      obtain ⟨c,u,v⟩ := wedge_same (triple_wedge H σ a) (triple_wedge H σ b) h
      exact Prod.ext c (Prod.ext u v)
    · exact (diff a q T.val h).elim
    · exact (diff b p S.val h.symm).elim
    · have i := disjoint_branches H _ _ _ _ h
      exact congrArg Sum.inr (Prod.ext i.1 i.2)
  have count := Fintype.card_le_of_injective put inj
  simp only [Label,Shape,Selection,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,Fintype.card_fin,card_powersetCard,card_univ] at count
  change _≤(copySets pathThree (enlarge H σ)).card
  unfold copies
  convert count using 1
  ring
end
end EdgeInducibility.LocalGraph.PathHost
