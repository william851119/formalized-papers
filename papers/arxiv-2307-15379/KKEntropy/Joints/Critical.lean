import KKEntropy.Joints.Incidence
import KKEntropy.Joints.Density
import Mathlib.Data.Finset.Max

namespace KKEntropy.Joints.Configuration
open Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    (C : Configuration K P L d)

/-- Keep the points of S and just the marked lines they use. -/
def induced (S : Finset P) : Configuration K S (C.linesOn S) d where
  point p := C.point p
  distinct _ _ eq := Subtype.ext (C.distinct eq)
  base l := C.base l
  direction l := C.direction l
  pick p i := ⟨C.pick p i, (C.mem_linesOn ..).2
    ⟨p,p.property,(C.mem_star ..).2 ⟨i,rfl⟩⟩⟩
  incident p i := C.incident p i
  independent p := C.independent p

omit [Fintype P] [Fintype L] in
theorem linesOn_image (S : Finset P) (T : Finset S) :
    ((C.induced S).linesOn T).image Subtype.val = C.linesOn (T.image Subtype.val) := by
  ext l
  constructor
  · intro hl
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hl
    obtain ⟨p,hp,i,hi⟩ := by simpa only [mem_linesOn,mem_star] using hm
    exact (C.mem_linesOn ..).2 ⟨p,mem_image_of_mem _ hp,(C.mem_star ..).2
      ⟨i,congrArg Subtype.val hi⟩⟩
  · intro hl
    obtain ⟨p,hp,hstar⟩ := (C.mem_linesOn ..).1 hl
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨i,rfl⟩ := (C.mem_star ..).1 hstar
    refine mem_image.mpr ⟨(C.induced S).pick q i,?_,rfl⟩
    exact ((C.induced S).mem_linesOn ..).2 ⟨q,hq,((C.induced S).mem_star ..).2 ⟨i,rfl⟩⟩

omit [Fintype P] [Fintype L] in
theorem induced_uses_lines (S : Finset P) : (C.induced S).linesOn univ = univ := by
  ext l
  have hl := (C.mem_linesOn ..).1 l.property
  obtain ⟨p,hp,h⟩ := hl
  obtain ⟨i,hi⟩ := (C.mem_star ..).1 h
  simp only [mem_univ,iff_true]
  exact ((C.induced S).mem_linesOn ..).2 ⟨⟨p,hp⟩,mem_univ _,
    ((C.induced S).mem_star ..).2 ⟨i,Subtype.ext hi⟩⟩

omit [Fintype P] [Fintype L] in
theorem linesOn_nonempty {S : Finset P} (hd : 0<d) (hS : S.Nonempty) :
    (C.linesOn S).Nonempty := by
  obtain ⟨p,hp⟩ := hS
  let i : Fin d := ⟨0,hd⟩
  exact ⟨C.pick p i,(C.mem_linesOn ..).2 ⟨p,hp,(C.mem_star ..).2 ⟨i,rfl⟩⟩⟩

/-- Among the densest point subsets, a smallest one has strictly
smaller density on every proper nonempty subset. -/
theorem exists_critical [Nonempty P] (hd : 0<d) :
    ∃ S : Finset P, S.Nonempty ∧ (C.induced S).Critical ∧
      (Fintype.card P:ℝ)/(Fintype.card L) ≤ (S.card:ℝ)/(C.linesOn S).card := by
  classical
  let subsets : Finset (Finset P) := univ.filter Finset.Nonempty
  have hU : (univ : Finset P) ∈ subsets := mem_filter.mpr ⟨mem_univ _,univ_nonempty⟩
  let density (S : Finset P) := (S.card:ℝ)/(C.linesOn S).card
  obtain ⟨A,hA,hmax⟩ := exists_max_image subsets density ⟨univ,hU⟩
  let best := subsets.filter (fun S => density S=density A)
  have Amem : A∈best := mem_filter.mpr ⟨hA,rfl⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image best Finset.card ⟨A,Amem⟩
  obtain ⟨Smem,eq⟩ := mem_filter.mp hS
  have Sne : S.Nonempty := (mem_filter.mp Smem).2
  have line_pos (V : Finset P) (hV : V.Nonempty) : (0:ℝ)<(C.linesOn V).card :=
    Nat.cast_pos.mpr (C.linesOn_nonempty hd hV).card_pos
  refine ⟨S,Sne,?_,?_⟩
  · intro T hT proper
    let V := T.image Subtype.val
    have Vne : V.Nonempty := hT.image _
    have Vsize : V.card=T.card := card_image_of_injective _ Subtype.val_injective
    have smaller : V.card<S.card := by
      rw [Vsize,← Fintype.card_coe S,← Finset.card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,proper⟩)
    have Vmem : V∈subsets := mem_filter.mpr ⟨mem_univ _,Vne⟩
    have strict : density V < density S := by
      rw [eq]
      refine lt_of_le_of_ne (hmax V Vmem) ?_
      intro same
      exact (not_le_of_gt smaller) (hmin V (mem_filter.mpr ⟨Vmem,same⟩))
    have prod := (div_lt_div_iff₀ (line_pos V Vne) (line_pos S Sne)).mp strict
    have natprod : V.card*(C.linesOn S).card < S.card*(C.linesOn V).card := by exact_mod_cast prod
    have line_size : ((C.induced S).linesOn T).card=(C.linesOn V).card := by
      rw [← C.linesOn_image S T,card_image_of_injective _ Subtype.val_injective]
    rw [Fintype.card_coe,Fintype.card_coe,line_size,← Vsize]
    simpa only [mul_comm S.card] using natprod
  · have Upos := line_pos univ univ_nonempty
    have subset : (C.linesOn univ).card ≤ Fintype.card L := card_le_univ _
    have frac : (Fintype.card P:ℝ)/Fintype.card L ≤ density univ := by
      dsimp [density]
      exact div_le_div_of_nonneg_left (by positivity) Upos (by exact_mod_cast subset)
    exact frac.trans ((hmax univ hU).trans_eq eq.symm)

end
end KKEntropy.Joints.Configuration
