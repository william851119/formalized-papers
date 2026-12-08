import KKEntropy.ProjectedLines
import KKEntropy.RainbowMain
import KKEntropy.RainbowTriangles

namespace KKEntropy.Questions
open Finset Higher.Induced
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {δ : ℕ}
variable (R B G : Finset (Finset V))

def palette : Fin 3 → Finset (Finset V) := ![R,B,G]

def paint (S : Finset V) : Option (Fin 3) :=
  if S∈R then some 0 else if S∈B then some 1 else if S∈G then some 2 else none

omit [Fintype V] in
private theorem paint_eq (rb : Disjoint R B) (rg : Disjoint R G) (bg : Disjoint B G)
    (i : Fin 3) (S : Finset V) : paint R B G S=some i ↔ S∈palette R B G i := by
  fin_cases i <;> simp [paint,palette] <;>
    grind [disjoint_left.mp rb,disjoint_left.mp rg,disjoint_left.mp bg]

theorem palette_mem (D : Finset V) (un : ∀ E∈R∪B∪G,E.card=δ+2) :
    D∈colorSets δ R B G ↔ D.card=δ+3 ∧ ∀ i : Fin 3,∃ v∈D,D.erase v∈palette R B G i := by
  have size (i : Fin 3) (E : Finset V) (h : E∈palette R B G i) : E.card=δ+2 := by
    apply un
    fin_cases i <;> simp [palette] at h <;> simp [*]
  simp only [colorSets,mem_filter,mem_powersetCard_univ]
  constructor
  · rintro ⟨sz,r,b,g⟩
    refine ⟨sz,fun i => ?_⟩
    have some : ∃ E∈palette R B G i,E⊆D := by fin_cases i <;> assumption
    obtain ⟨E,hE,sub⟩ := some
    obtain ⟨v,hv,rfl⟩ := erase_rep sub (by rw [sz,size _ _ hE])
    exact ⟨v,hv,hE⟩
  · rintro ⟨sz,faces⟩
    have some (i : Fin 3) : ∃ E∈palette R B G i,E⊆D := by
      obtain ⟨v,hv,h⟩ := faces i
      exact ⟨_,h,erase_subset ..⟩
    exact ⟨sz,some 0,some 1,some 2⟩

/-- The δ=0 upper bound in Question 5.3 is precisely Theorem 1.1. -/
theorem question5_3_zero : Question5_3Bound 0 2 := by
  intro n R B G un rb rg bg
  let C := paint R B G
  have sets : colorSets 0 R B G=Rainbow.triangles C := by
    ext D
    rw [palette_mem _ _ _ D un,Rainbow.mem_triangles_iff_faces]
    simp_rw [show ∀ S i,C S=some i ↔ S∈palette R B G i from fun S i => paint_eq _ _ _ rb rg bg i S]
  have edges (i : Fin 3) : Rainbow.edges C i=palette R B G i := by
    ext E
    rw [Rainbow.mem_edges,show C E=some i ↔ _ from paint_eq _ _ _ rb rg bg i E]
    refine ⟨And.right,fun h => ⟨un E ?_,h⟩⟩
    fin_cases i <;> simp [palette] at h <;> simp [*]
  have sharp := Rainbow.theorem1_1 C
  rw [edges,edges,edges,←sets] at sharp
  exact_mod_cast sharp

/-- The colored projections retain one incident line of each prescribed color. -/
theorem projected_colors (un : ∀ E∈R∪B∪G,E.card=δ+2)
    (rb : Disjoint R B) (rg : Disjoint R G) (bg : Disjoint B G) :
    ∃ C : Joints.Configuration ℝ (colorSets δ R B G)
      ((i : Fin 3) × ↥(palette R B G i)) 3,∀ D i,(C.pick D i).1=i := by
  classical
  let A := colorSets δ R B G
  let t := parameters V
  let N := evaluationNodes t 3
  have ex (D : A) (i : Fin 3) : ∃ v∈D.val,D.val.erase v∈palette R B G i :=
    ((palette_mem _ _ _ D.val un).mp D.property).2 i
  choose f memV good using ex
  have inj (D : A) : Function.Injective (f D) := by
    intro i j eq
    have hi := (paint_eq _ _ _ rb rg bg i _).mpr (good D i)
    have hj := (paint_eq _ _ _ rb rg bg j _).mpr (good D j)
    exact Option.some.inj (hi.symm.trans (eq ▸ hj))
  let I (D : A) := univ.image (f D)
  let v (D : A) : Fin 3 ≃ I D := Equiv.ofBijective
    (fun i => ⟨f D i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ eq => inj D (congrArg Subtype.val eq),fun ⟨x,hx⟩ => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact ⟨i,rfl⟩⟩
  refine ⟨
    { point := fun D j => (point t D.val).eval (N.node j)
      distinct := fun _ _ eq => Subtype.ext (N.separates 0 (congrFun eq 0))
      base := fun E j => N.node j*(point t E.2.val).eval (N.node j)
      direction := fun E j => (point t E.2.val).eval (N.node j)
      pick := fun D i => ⟨i,⟨_,good D i⟩⟩
      incident := ?_
      independent := ?_ }, fun _ _ => rfl⟩
  · intro D i
    refine ⟨-t (f D i),?_⟩
    funext j
    have eq : point t D.val=(Polynomial.X-Polynomial.C (t (f D i)))*point t (D.val.erase (f D i)) := by
      rw [mul_comm]; exact (prod_erase_mul D.val _ (memV D i)).symm
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C]
    ring
  · intro D
    apply projected_independent N D.val (I D) _ (v D)
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact memV D i

end
end KKEntropy.Questions
