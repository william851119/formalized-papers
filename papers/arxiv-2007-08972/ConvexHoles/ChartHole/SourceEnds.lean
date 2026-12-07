import ConvexHoles.ChartHole.Chain
import ConvexHoles.PentagonIslands

namespace ConvexHoles
open Finset
open scoped Classical Topology
noncomputable section

theorem generalPosition_fiberBound {n : ℕ} {S : Finset (Space n)} (gp : GeneralPosition S) :
    FiberBound S n := by
  intro i r
  let X : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
  let v : Space n := EuclideanSpace.single i r
  let P := AffineSubspace.mk' v X.toLinearMap.ker
  have ker : X.toLinearMap.ker ≠ ⊤ := by
    intro eq
    have h : EuclideanSpace.single i (1 : ℝ) ∈ X.toLinearMap.ker := eq ▸ Submodule.mem_top
    have zero : X (EuclideanSpace.single i (1 : ℝ))=0 := h
    simp [X,EuclideanSpace.proj] at zero
  have dim : Module.finrank ℝ P.direction < n := by
    rw [show P.direction=X.toLinearMap.ker from AffineSubspace.direction_mk' ..]
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_lt ker
  have sub : S.filter (fun x => x i=r) ⊆ S.filter (· ∈ P) := by
    intro x hx
    obtain ⟨hs,eq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hs,AffineSubspace.mem_mk'.mpr ?_⟩
    change x i-v i=0
    simp [v,eq]
  exact (Finset.card_le_card sub).trans ((gp P dim).trans (by omega))

theorem cleanHole_isHole {n : ℕ} [NeZero n] {S A : Finset (Space n)} (h : CleanHole S A) :
    IsHole S A :=
  ⟨h.1,h.2.1,Set.disjoint_left.mpr (fun x hx inside =>
    extreme_outside_interior (h.2.1 x (h.2.2 x hx (interior_subset inside))) inside)⟩

theorem FiberBound.dropHeight {n D : ℕ} {S : Finset (Space (n+1))} (fib : FiberBound S D) :
    FiberBound (S.image (ConvexHoles.dropHeight n)) D := by
  intro i t
  let f := ConvexHoles.dropHeight n
  let U := S.filter (fun a => a i.castSucc=t)
  have sub : (S.image f).filter (fun x => x i=t) ⊆ U.image f := by
    intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
    exact mem_image_of_mem f (mem_filter.mpr ⟨ha,eq⟩)
  exact (Finset.card_le_card sub).trans (card_image_le.trans (fib i.castSucc t))

theorem card_le_mul_dropHeight {n D : ℕ} {S : Finset (Space (n+1))} (hn : 0<n)
    (fib : FiberBound S D) : S.card ≤ D*(S.image (dropHeight n)).card := by
  let i : Fin n := ⟨0,hn⟩
  apply card_le_mul_card_image
  intro y _
  refine (Finset.card_le_card (t:=S.filter (fun a => a i.castSucc=y i)) ?_).trans (fib i.castSucc _)
  intro a ha
  obtain ⟨hs,eq⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs,congrArg (fun x : Space n => x i) eq⟩

theorem card_le_two_mul_of_two_heights {n D : ℕ} {S : Finset (Space (n+1))}
    (fib : FiberBound S D) (two : (S.image (fun x => x (Fin.last n))).card ≤ 2) :
    S.card ≤ 2*D := by
  have h := card_le_mul_card_image (f:=fun x : Space (n+1) => x (Fin.last n)) S D
    (fun z _ => fib (Fin.last n) z)
  simpa [Nat.mul_comm D 2] using h.trans (Nat.mul_le_mul_left D two)

theorem one_dimensional_clean_hole (S : Finset (Space 1)) (sz : 2≤S.card) :
    ∃ A : Finset (Space 1), A.card=2 ∧ CleanHole S A := by
  let X : Space 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have inj : Function.Injective X := by
    intro x y eq
    ext i
    rwa [Subsingleton.elim i (0 : Fin 1)]
  obtain ⟨a,ha,least⟩ := exists_min_image S X (card_pos.mp (by omega))
  have rest : (S.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨b,hb,next⟩ := exists_min_image (S.erase a) X rest
  obtain ⟨ba,bs⟩ := mem_erase.mp hb
  have ab := lt_of_le_of_ne (least b bs) (fun eq => ba (inj eq).symm)
  let p : Fin 2 → Space 1 := ![a,b]
  have sub (i) : p i∈S := by fin_cases i <;> assumption
  have mono : StrictMono (fun i => X (p i)) := by
    intro i j h
    have hi : i=0 := Fin.ext (by change i.val=0; omega)
    have hj : j=1 := Fin.ext (by change j.val=1; omega)
    subst i j
    exact ab
  have injp : Function.Injective p := fun x y eq => mono.injective (congrArg X eq)
  refine ⟨univ.image p,by rw [card_image_of_injective _ injp]; simp,?_⟩
  apply chain_clean_hole X 0 p S (by decide) sub mono
  · intro i j l ij jl
    omega
  · intro i j ord u hu lo hi
    have ie : i=0 := Fin.ext (by omega)
    have je : j=1 := Fin.ext (by omega)
    subst i j
    change X a<X u at lo
    change X u<X b at hi
    have mem := mem_erase.mpr ⟨(fun e => lo.ne (congrArg X e.symm)),hu⟩
    exact (hi.not_ge (next u mem)).elim
  · simp

end
end ConvexHoles
