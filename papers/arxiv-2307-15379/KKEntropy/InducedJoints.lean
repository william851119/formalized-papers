import KKEntropy.InducedCoordinates
import KKEntropy.Joints.Configuration

namespace KKEntropy.Higher.Induced
open Polynomial Finset
open scoped Polynomial Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem chart_coeff (p : {p : ℝ[X] // p.Monic ∧ p.natDegree=d}) (i : Fin d) :
    monicChart d p i = p.val.coeff i := by
  change (p.val-X^d).coeff i = p.val.coeff i
  simp [coeff_X_pow,ne_of_lt i.isLt]

/-- The generically induced configuration in the actual coordinates of
the multijoints theorem. A line is indexed by its color and its face. -/
def configuration (col : Coloring V d) (t : V ↪ ℝ) :
    KKEntropy.Joints.Configuration ℝ (cliques col) (Σ i : Fin d,↥(edges col i)) d := by
  let pt (s : cliques col) : {p : ℝ[X] // p.Monic ∧ p.natDegree=d} :=
    ⟨point t s.val,point_monic ..,by rw [point_degree,cliques_uniform col s.val s.property]⟩
  let face (s : cliques col) (i : Fin d) := s.val.erase ((labels col s.property i).val)
  have edge (s : cliques col) (i : Fin d) : face s i∈edges col i :=
    (((rainbow_configuration col t).2.2 s.val s.property).1 i).1
  refine {
    point := fun s => monicChart d (pt s)
    distinct := fun s q h => Subtype.ext ((point_injective t)
      (congrArg Subtype.val ((monicChart d).injective h)))
    base := fun l i => (X*point t l.2.val).coeff i
    direction := fun l i => (point t l.2.val).coeff i
    pick := fun s i => ⟨i,⟨face s i,edge s i⟩⟩
    incident := ?_
    independent := ?_ }
  · intro s i
    have on := point_on_face t s.val (labels col s.property i).property
    rw [line_direction] at on
    obtain ⟨a,eq⟩ := on
    refine ⟨a,?_⟩
    funext j
    rw [chart_coeff]
    change (point t s.val).coeff j=_
    rw [←eq,coeff_add,coeff_smul]
    rfl
  · intro s
    let dir (i : Fin d) : degreeLT ℝ d := ⟨point t (face s i),mem_degreeLT.mpr (by
      rw [degree_eq_natDegree (point_monic t (face s i)).ne_zero,point_degree]
      apply WithBot.coe_lt_coe.mpr
      dsimp [face]
      rw [card_erase_of_mem ((labels col s.property i).property),cliques_uniform col s.val s.property]
      have := i.isLt
      omega)⟩
    have lin : LinearIndependent ℝ dir := LinearIndependent.of_comp (degreeLT ℝ d).subtype
      (directions_independent t col s.property)
    exact lin.map' (degreeLTEquiv ℝ d).toLinearMap (LinearEquiv.ker _)

theorem configuration_color (col : Coloring V d) (t : V ↪ ℝ) (s : cliques col) (i : Fin d) :
    ((configuration col t).pick s i).1=i := rfl

end
end KKEntropy.Higher.Induced
