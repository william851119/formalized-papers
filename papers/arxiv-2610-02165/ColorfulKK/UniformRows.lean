import ColorfulKK.TriangleExtensions

namespace ColorfulKK
open Finset CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents
open scoped Classical
noncomputable section
variable {Ω T V : Type*} [Fintype Ω] [Fintype T] [Fintype V]

def completions (look : Ω→T) (X : Ω→V) (a : Ω) :=
  (univ.filter (fun b=>look b=look a)).image X

omit [Fintype T] [Fintype V] in
theorem completions_nonempty (look : Ω→T) (X : Ω→V) (a : Ω) : (completions look X a).Nonempty :=
  ⟨X a,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩

theorem uniform_push_at (P : Law Ω) (value : ℝ) (flat : ∀a,P.mass a=value) (Y : Ω→T) (y : T) :
    (push P Y).mass y=((univ.filter (fun a=>Y a=y)).card:ℝ)*value := by
  rw [push_mass,←sum_filter]
  simp only [flat,sum_const,nsmul_eq_mul]

/-- Conditionally on a fixed observation of a uniform ordered configuration,
an injective completion is uniform on the set of admissible vertices. -/
theorem uniform_row {P : Law Ω} (value : ℝ) (positive : 0<value) (flat : ∀a,P.mass a=value)
    (look : Ω→T) (X : Ω→V) (inj : Function.Injective (fun a=>(look a,X a))) (a : Ω) :
    rowLaw P look X (look a)=uniform (completions look X a) (completions_nonempty ..) := by
  classical
  letI : DecidableEq (T×V) := Classical.decEq _
  let F := univ.filter fun b=>look b=look a
  let S := completions look X a
  have base : (push P look).mass (look a)=(F.card:ℝ)*value := uniform_push_at P value flat look (look a)
  have card : S.card=F.card := card_image_of_injOn (fun b hb c hc eq=>inj (Prod.ext
    ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm) eq))
  have num : 0<(F.card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ : 0<F.card)
  have pos : 0<(push P look).mass (look a) := base ▸ mul_pos num positive
  apply Law.ext_mass
  intro v
  rw [rowLaw,dif_pos pos,uniform_mass]
  change ((push P (fun b=>(look b,X b))).mass (look a,v))/(push P look).mass (look a)=if v∈S then (S.card:ℝ)⁻¹ else 0
  rw [base,uniform_push_at P value flat,card]
  let Fv := univ.filter (fun b=>(look b,X b)=(look a,v))
  by_cases hv : v∈S
  · obtain ⟨b,hb,hv'⟩ := mem_image.mp hv
    have focus : Fv={b} := by
      ext c
      simp only [Fv,mem_filter,mem_univ,true_and,mem_singleton]
      have spec : (look b,X b)=(look a,v) := Prod.ext (mem_filter.mp hb).2 hv'
      exact ⟨fun h=>inj (h.trans spec.symm),fun h=>h ▸ spec⟩
    change (Fv.card:ℝ)*value/((F.card:ℝ)*value)=_
    rw [focus,card_singleton,if_pos hv]
    push_cast
    field_simp
  · have focus : Fv=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have e := (mem_filter.mp hb).2
      exact hv (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst e⟩,congrArg Prod.snd e⟩)
    change (Fv.card:ℝ)*value/((F.card:ℝ)*value)=_
    rw [focus,card_empty,if_neg hv]
    simp

end
noncomputable section
namespace Triangle
variable {V : Type*} [Fintype V] {r : ℕ} [DecidableEq V] (G : Graph V r)

def fiber (i : Fin 3) (a : Ω G) := completions (look G i) (G.vertex i) a

theorem mem_fiber (i : Fin 3) (a : Ω G) (v : V) : v∈fiber G i a ↔ Candidate G i a v := by
  simp only [fiber,completions,mem_image,mem_filter,mem_univ,true_and,Candidate]
  exact exists_congr fun _=>and_congr eq_comm Iff.rfl

theorem uniform_extension_row (ne : Nonempty (Ω G)) (i : Fin 3) (a : Ω G) :
    rowLaw (Ordered.law ne) (look G i) (G.vertex i) (look G i a)=
      uniform (fiber G i a) (completions_nonempty ..) := by
  letI := ne
  have cn : 0<Fintype.card (Ω G) := Fintype.card_pos_iff.mpr ne
  have val : (0:ℝ)<Fintype.card (Ω G) := by exact_mod_cast cn
  apply uniform_row (Fintype.card (Ω G):ℝ)⁻¹ (inv_pos.mpr val) (Ordered.law_mass ne)
  intro x y e
  apply rest_joint_injective G i
  have obs : look G i x=look G i y := congrArg Prod.fst e
  have restEq : rest G i x=rest G i y := congrArg Prod.fst obs
  have vertEq : G.vertex i x=G.vertex i y := congrArg Prod.snd e
  exact Prod.ext restEq vertEq

end Triangle
end
end ColorfulKK
