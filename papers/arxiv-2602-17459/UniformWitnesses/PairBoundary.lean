import UniformWitnesses.ApproxPairs
import Mathlib.Data.Fintype.Prod

namespace UniformWitnesses.PairBoundary
open Finset

/-- Four ground-set vertices, four distinct centers, and two private coordinates for
each of the six petals at each center. -/
abbrev V := Fin 56
private def ground : Finset V := {0,1,2,3}
private def base (i : Fin 4) : Finset V :=
  match i.val with
  | 0 => {0,1}
  | 1 => {1,2}
  | 2 => {2,3}
  | _ => {3,0}
private def c (i : Fin 4) : V := ⟨4+i.val,by omega⟩
private def group (B : Finset V) : Fin 4 :=
  if B=base 0 then 0 else if B=base 1 then 1 else if B=base 2 then 2 else 3
private def center (B : Finset V) := c (group B)
private def petal (i : Fin 4) (j : Fin 6) : Finset V :=
  {c i, ⟨8+12*i.val+2*j.val,by omega⟩, ⟨9+12*i.val+2*j.val,by omega⟩}
private def row (a : Fin 4 × Fin 6) := base a.1 ∪ petal a.1 a.2
private def F := univ.image row
private def W (X : Finset V) := X∩ground
private theorem group_base : ∀ i, group (base i)=i := by decide
private theorem c_inj : Function.Injective c := fun _ _ h => Fin.ext (by simpa [c] using congrArg Fin.val h)
private theorem base_inj : Function.Injective base :=
  fun i j h => by simpa only [group_base] using congrArg group h
private theorem row_size : ∀ a, (row a).card=5 := by decide
private theorem row_base : ∀ a, W (row a)=base a.1 := by decide
private theorem base_size : ∀ i, (base i).card=2 := by decide
private theorem missing : ∀ a b, row a∩row b≠base a.1 := by
  set_option maxRecDepth 10000 in decide
private theorem base_hits : ∀ i a, base i⊆row a → c i∈row a := by decide
private theorem base_away : ∀ i j, c i∉base j := by decide
private theorem ground_data : ∀ i, base i⊆ground ∧ c i∉ground := by decide

/-- For each fixed witness, the six initial residual sets in the proof of Lemma 2.2
are distinct and form a sunflower with exactly the singleton used in the model. -/
theorem sunflower_step : ∀ i j k, row (i,j)\base i=petal i j ∧
    (j≠k → petal i j≠petal i k ∧ petal i j∩petal i k={c i}) := by decide

private def cores (B : Finset V) : Finset (Finset V) :=
  if B=base (group B) then {{center B}} else ∅

private theorem core_mem {A B : Finset V} :
    A∈cores B ↔ B=base (group B) ∧ A={center B} := by
  unfold cores
  split <;> simp only [mem_singleton,notMem_empty] <;> tauto

private theorem core_base (i : Fin 4) : {c i}∈cores (base i) :=
  core_mem.mpr (by simp [center,group_base])

private def model (B : Finset V) : Model F W B 4 2 where
  cores := cores B
  small A h := by rw [(core_mem.mp h).2,card_singleton]; decide
  away A h := by
    obtain ⟨b,a⟩ := core_mem.mp h
    rw [a,disjoint_singleton_left]
    exact b ▸ base_away (group (base (group B))) (group B)
  intersects A h A' h' := by
    rw [(core_mem.mp h).2,(core_mem.mp h').2]
    simp
  covers X hx eq := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    rw [row_base] at eq
    subst B
    exact ⟨_,core_base _,singleton_subset_iff.mpr (base_hits _ _ subset_union_left)⟩
  hits X hx sub A h := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,ha⟩ := core_mem.mp h
    rw [ha]
    exact ⟨_,mem_inter.mpr ⟨mem_singleton_self _,base_hits _ _ (hb ▸ sub)⟩⟩
  bounded := by
    unfold cores
    split <;> simp only [card_singleton,card_empty] <;> decide

private def system : System V 4 2 where
  F := F
  W := W
  model := model
  center := center
  uniform X h := by obtain ⟨a,_,rfl⟩ := mem_image.mp h; exact row_size a
  witness X h := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    rw [row_base]
    refine ⟨⟨subset_union_left,?_⟩,base_size _⟩
    intro Y h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact missing a b
  center_spec B h := by
    obtain ⟨x,hx⟩ := h
    exact core_mem.mpr ⟨(core_mem.mp hx).1,rfl⟩

private theorem base_mem (i : Fin 4) : base i∈system.B1 := by
  classical
  simp only [System.B1,mem_filter]
  refine ⟨?_,c i,core_base i⟩
  exact mem_image.mpr ⟨row (i,0),mem_image_of_mem _ (mem_univ _),row_base _⟩

/-- The printed multiplicity bound in the proof of Claim 2.9 fails for the actual
pair relation and a four-set in a uniform two-witness system. -/
theorem printed_multiplicity_fails : ∃ (M : System V 4 2) (E : Finset V), E.card=4 ∧
    ((4 : ℕ).choose 2)*((4-2 : ℕ).choose 2)<(M.pairs.filter (fun p => E∈M.forbidden p.1 p.2)).card := by
  classical
  refine ⟨system,ground,by decide,?_⟩
  let P := (univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1≠p.2
  have pc : P.card=12 := by decide
  let f (p : Fin 4 × Fin 4) := (base p.1,base p.2)
  have emb : Function.Injective f :=
    fun _ _ eq => Prod.ext (base_inj (congrArg Prod.fst eq)) (base_inj (congrArg Prod.snd eq))
  have sub : P.image f ⊆ system.pairs.filter (fun p => ground∈system.forbidden p.1 p.2) := by
    rintro _ he
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp he
    have diff : i≠j := (mem_filter.mp hp).2
    have ci : system.center (base i)=c i := congrArg c (group_base i)
    have cj : system.center (base j)=c j := congrArg c (group_base j)
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨base_mem _,base_mem _⟩,?_,?_,?_⟩
      · exact fun eq => diff (c_inj (ci.symm.trans (eq.trans cj)))
      · exact ci ▸ base_away i j
      · exact cj ▸ base_away j i
    · apply mem_filter.mpr
      exact ⟨mem_powersetCard_univ.mpr (by decide), union_subset (ground_data i).1 (ground_data j).1,
        ci ▸ (ground_data i).2,cj ▸ (ground_data j).2⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ emb,pc] at count
  exact lt_of_lt_of_le (by decide : ((4 : ℕ).choose 2)*((4-2 : ℕ).choose 2)<12) count

end UniformWitnesses.PairBoundary
