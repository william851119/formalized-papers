import TightJoints.Varieties.CountingConsequences
import TightJoints.PackingLimit

namespace TightJoints.Multiplicity.GeneralPosition
open Curves Varieties SetTheory Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {r : ℕ} (m : Fin r→ℕ) (N : ℕ)

/-- At a general-position joint every selection of the required number
of incident varieties of each color is transverse. Here class i has
mᵢ N labels, to examine the limiting sharpness of Proposition 6.5. -/
abbrev Labels := (i : Fin r) × Fin (m i*N)
abbrev Selections := (i : Fin r) → ↥((univ : Finset (Fin (m i*N))).powersetCard (m i))
private def assemble (S : Selections m N) : Finset (Labels m N) := univ.sigma fun i=> (S i).val
def choices : Finset (Finset (Labels m N)) := univ.image (assemble m N)

private def part (E : Finset (Labels m N)) (i : Fin r) := univ.filter fun j => Sigma.mk i j∈E

private theorem part_assemble (S : Selections m N) (i : Fin r) :
    part m N (assemble m N S) i=(S i).val := by ext j; simp [part,assemble]

private theorem part_card (E : Finset (Labels m N)) (i : Fin r) :
    (part m N E i).card=(E.filter (fun v=>v.1=i)).card := by
  let inj : Fin (m i*N) ↪ Labels m N :=
    ⟨fun j => (⟨i,j⟩ : Labels m N),fun _ _ h=>by simpa using h⟩
  have eq : (part m N E i).map inj=E.filter (fun v=>v.1=i) := by
    ext ⟨c,j⟩
    constructor
    · rintro h
      obtain ⟨v,hv,eq⟩ := mem_map.mp h
      change (⟨i,v⟩ : Labels m N)=⟨c,j⟩ at eq
      exact mem_filter.mpr ⟨eq ▸ (mem_filter.mp hv).2,(congrArg Sigma.fst eq).symm⟩
    · intro h
      obtain rfl : c=i := (mem_filter.mp h).2
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).1⟩,rfl⟩
  exact (card_map ..).symm.trans (congrArg card eq)

theorem mem_choices (E : Finset (Labels m N)) :
    E∈choices m N ↔ ∀i,(E.filter (fun v=>v.1=i)).card=m i := by
  constructor
  · intro h i
    obtain ⟨S,_,rfl⟩ := mem_image.mp h
    rw [←part_card,part_assemble]
    exact (mem_powersetCard.mp (S i).prop).2
  · intro h
    let S : Selections m N := fun i=>⟨part m N E i,mem_powersetCard.mpr
      ⟨subset_univ _,(part_card ..).trans (h i)⟩⟩
    refine mem_image.mpr ⟨S,mem_univ _,?_⟩
    ext ⟨i,j⟩
    simp [assemble,S,part]

theorem edges_general_position {K : Type*} [Field K] {d : ℕ} (W : Labels m N→Variety K d)
    (p : Point d K) (transverse : ∀ E, (∀i,(E.filter (fun v : Labels m N=>v.1=i)).card=m i) →
       IsJoint W p E) : edgesAt W Sigma.fst m p=choices m N := by
  ext E
  rw [mem_edgesAt,mem_choices]
  exact ⟨And.right,fun h=>⟨transverse _ h,h⟩⟩

theorem choices_card : (choices m N).card=∏i,(m i*N).choose (m i) := by
  have inj : Function.Injective (assemble m N) := by
    intro S T eq
    funext i
    exact Subtype.ext ((part_assemble m N S i).symm.trans
      ((congrArg (fun E=>part m N E i) eq).trans (part_assemble m N T i)))
  simp only [choices,card_image_of_injective _ inj,card_univ,Selections,Fintype.card_pi,
    Fintype.card_coe,card_powersetCard,Fintype.card_fin]

theorem choices_live (pos : 0<N) : Nonempty (choices m N) := by
  apply Fintype.card_pos_iff.mp
  rw [Fintype.card_coe,choices_card]
  exact prod_pos fun i _ => Nat.choose_pos (Nat.le_mul_of_pos_right _ pos)

/-- Each marginal is observed by sampling one vertex of the edge uniformly.
There are at most s N possible vertices, giving ν* ≤ N. -/
theorem entropy_cap (pos : 0<N) (sp : 0<order m) :
    @entropyMultiplicity (Labels m N) _ (choices m N) (choices_live m N pos) (order m)≤N := by
  let G := choices m N
  letI := choices_live m N pos
  let s := order m
  let μ := optimal G s
  have prob : μ ∈ stdSimplex ℝ G := (exists_optimal G s).choose_spec.1
  have uniform (e : G) : e.val.card=s := by
    have count := (mem_choices m N e.val).mp e.prop
    simpa only [count,s,order] using card_eq_sum_card_fiberwise (s:=e.val) (t:=univ)
      (f:=Sigma.fst) (fun _ _ => mem_univ _)
  let Q := vertexLaw G s sp uniform μ prob
  have h := (proposition5 Q).1
  have ncard : Fintype.card (Labels m N)=s*N := by simp [Labels,Fintype.card_sigma,s,order,sum_mul]
  have count := card_le_univ (support Q)
  rw [ncard] at count
  have supportPos : 0<((support Q).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (support_nonempty Q))
  have two : 0<log 2 := log_pos (by norm_num)
  have ent := vertex_entropy G s sp uniform μ prob
  change log (value G s μ)/log 2=bits Q-log (s:ℝ)/log 2 at ent
  have b := log_le_log supportPos (Nat.cast_le.mpr count)
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr sp.ne') (Nat.cast_ne_zero.mpr pos.ne')] at b
  have goal := (div_le_div_iff_of_pos_right two).mp (show log (value G s μ)/log 2≤log (N:ℝ)/log 2 by
    rw [ent,sub_le_iff_le_add]
    exact h.trans (by rw [←add_div]; exact div_le_div_of_nonneg_right (by linarith) two.le))
  exact (log_le_log_iff (exp_pos _) (Nat.cast_pos.mpr pos)).mp goal

end
end TightJoints.Multiplicity.GeneralPosition
