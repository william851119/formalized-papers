import KKEntropy.Higher

namespace KKEntropy.Higher
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

/-- The link discards the distinguished vertex and the last color. -/
def link (C : Coloring V (m+1)) (v : V) : Coloring V m := fun e =>
  if v∈e then none else (C (insert v e)).bind (fun i => if h : i.val<m then some ⟨i.val,h⟩ else none)

omit [Fintype V] in
theorem link_color (C : Coloring V (m+1)) (v : V) (e : Finset V) (i : Fin m) :
    link C v e=some i ↔ v∉e ∧ C (insert v e)=some i.castSucc := by
  classical
  by_cases hv : v∈e
  · simp [link,hv]
  · simp only [link,hv,if_false,true_and,not_false_eq_true]
    cases hc : C (insert v e) with
    | none => simp
    | some j =>
      by_cases h : j.val<m
      · simp only [Option.bind_some,dif_pos h,Option.some.injEq]
        exact ⟨fun eq => Fin.ext (congrArg (fun z : Fin m => z.val) eq),fun eq => Fin.ext (congrArg (fun z : Fin (m+1) => z.val) eq)⟩
      · simp only [Option.bind_some,dif_neg h,reduceCtorEq,Option.some.injEq,false_iff]
        exact fun eq => h (eq ▸ i.isLt)

theorem link_edges_count (C : Coloring V (m+1)) (v : V) (i : Fin m) :
    (edges (link C v) i).card=((edges C i.castSucc).filter (v∈·)).card := by
  classical
  apply card_bij' (fun e _ => insert v e) (fun e _ => e.erase v)
  case hi =>
    intro e he
    obtain ⟨size,col⟩ := (mem_edges ..).mp he
    obtain ⟨absent,col⟩ := (link_color ..).mp col
    exact mem_filter.mpr ⟨(mem_edges ..).mpr
      ⟨by rw [card_insert_of_notMem absent,size]; have hi := i.isLt; omega,col⟩,mem_insert_self ..⟩
  case hj =>
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨size,col⟩ := (mem_edges ..).mp he
    exact (mem_edges ..).mpr ⟨by rw [card_erase_of_mem hv,size]; omega,
      (link_color ..).mpr ⟨by simp,by rwa [insert_erase hv]⟩⟩
  case left_inv =>
    intro e he
    exact erase_insert ((link_color ..).mp ((mem_edges ..).mp he).2).1
  case right_inv =>
    intro e he
    exact insert_erase (mem_filter.mp he).2

theorem link_edge_sum (C : Coloring V (m+1)) (i : Fin m) :
    ∑ v, (edges (link C v) i).card = m*(edges C i.castSucc).card := by
  classical
  simp_rw [link_edges_count,card_filter]
  rw [sum_comm]
  have totals (e : Finset V) (he : e∈edges C i.castSucc) :
      (∑ v : V, if v∈e then 1 else 0)=m := by
    simpa using ((mem_edges ..).mp he).1
  rw [sum_congr rfl totals]
  simp [Nat.mul_comm]

def rootedAt (C : Coloring V (m+1)) (v : V) :=
  (univ : Finset (cliques C)).filter (fun S => ((labels C S.property) (Fin.last m)).val=v)

theorem sum_root_counts (C : Coloring V (m+1)) :
    ∑ v, (rootedAt C v).card = (cliques C).card := by
  classical
  rw [←show (univ : Finset (cliques C)).card=(cliques C).card by simp]
  exact (card_eq_sum_card_fiberwise (t := univ) (f := fun S : cliques C =>
    ((labels C S.property) (Fin.last m)).val) (fun _ _ => mem_univ _)).symm

theorem rooted_link_bounds (C : Coloring V (m+1)) (v : V) :
    (rootedAt C v).card ≤ (cliques (link C v)).card ∧
    (rootedAt C v).card ≤ (edges C (Fin.last m)).card := by
  classical
  let f (S : cliques C) := S.val.erase v
  have root {S : cliques C} (hS : S∈rootedAt C v) := (mem_filter.mp hS).2
  have vin {S : cliques C} (hS : S∈rootedAt C v) : v∈S.val :=
    root hS ▸ ((labels C S.property) (Fin.last m)).property
  have small {S : cliques C} (hS : S∈rootedAt C v) : (f S).card=m := by
    dsimp [f]; rw [card_erase_of_mem (vin hS),cliques_uniform C _ S.property]; omega
  have inj : Set.InjOn f (rootedAt C v) := by
    intro S hS T hT he
    apply Subtype.ext
    simpa only [f,insert_erase (vin hS),insert_erase (vin hT)] using congrArg (insert v) he
  constructor
  · apply card_le_card_of_injOn f _ inj
    intro S hS
    refine (mem_cliques ..).mpr ⟨small hS,fun i => ?_⟩
    let x := (labels C S.property) i.castSucc
    have xv : x.val≠v := by
      rw [←root hS]
      exact fun he => (Fin.castSucc_ne_last i) ((labels C S.property).injective (Subtype.ext he))
    refine ⟨x.val,mem_erase.mpr ⟨xv,x.property⟩,(link_color ..).mpr ⟨?_,?_⟩⟩
    · exact fun hv => (notMem_erase v S.val) (mem_of_mem_erase hv)
    · change C (insert v ((S.val.erase v).erase x.val))=some i.castSucc
      rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨Ne.symm xv,vin hS⟩)]
      exact labels_color C S.property i.castSucc
  · apply card_le_card_of_injOn f _ inj
    intro S hS
    refine (mem_edges ..).mpr ⟨by simpa using small hS,?_⟩
    change C (S.val.erase v)=_
    rw [←root hS]
    exact labels_color C S.property (Fin.last m)

end
end KKEntropy.Higher
