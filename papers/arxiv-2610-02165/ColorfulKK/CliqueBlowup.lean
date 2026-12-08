import ColorfulKK.CompleteColoring
import ColorfulKK.CliqueCount

namespace ColorfulKK.Clique
open CliquePowers Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r d : ℕ} (G : Graph V r)

def blowup (b : ℕ) : Graph (V × Fin b) r where
  color x y := G.color x.1 y.1
  loopless x := G.loopless x.1
  symm x y := G.symm x.1 y.1

/-- Conditions on a tuple indexed by distinct positions. Edge presence
also forces distinct vertices, since loops have no color. -/
def properTuple (x : Fin d → V) : Prop :=
  (∀ i j, i ≠ j → (G.color (x i) (x j)).isSome = true) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → G.color (x i) (x j) ≠ G.color (x i) (x k)

omit [Fintype V] [DecidableEq V] in
theorem properTuple_injective {x : Fin d → V} (h : properTuple G x) : Function.Injective x := by
  intro i j eq
  by_contra ij
  simpa [eq,G.loopless] using h.1 i j ij

private def asSample (x : Fin d → V) (h : properTuple G x) : G.Sample d := by
  let f : Fin d ↪ V := ⟨x,properTuple_injective G h⟩
  let a := Ordered.ofEmbedding f
  have eq : a.1.val = univ.image x := (Ordered.vertices a).symm
  have mem : a.1.val ∈ G.cliques d := by
    apply G.mem_cliques.mpr
    refine ⟨(mem_powersetCard.mp a.1.prop).2, ?_⟩
    rw [eq]
    constructor
    · intro u hu v hv uv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact h.1 i j (fun e => uv (congrArg x e))
    · intro u hu v hv w hw uv uw vw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      obtain ⟨k,_,rfl⟩ := mem_image.mp hw
      exact h.2 i j k (fun e => uv (congrArg x e)) (fun e => uw (congrArg x e))
        (fun e => vw (congrArg x e))
  exact ⟨⟨a.1.val,mem⟩,a.2⟩

def tupleEquiv : G.Sample d ≃ {x : Fin d → V // properTuple G x} where
  toFun a := ⟨Ordered.tuple a, fun _ _ ij => G.colored a ij, fun _ _ _ ij ik jk => G.proper_at a ij ik jk⟩
  invFun x := asSample G x.val x.prop
  left_inv _ := Ordered.tuple_distinguishes rfl
  right_inv _ := rfl

private def liftedTuple (b d : ℕ) :
    {x : Fin d → V × Fin b // properTuple (blowup G b) x} ≃
      {x : Fin d → V // properTuple G x} × (Fin d → Fin b) where
  toFun x := (⟨fun i => (x.val i).1,x.prop⟩,fun i => (x.val i).2)
  invFun t := ⟨fun i => (t.1.val i,t.2 i),t.1.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem blowup_count (b d : ℕ) : ((blowup G b).cliques d).card = (G.cliques d).card * b^d := by
  let e := (tupleEquiv (d:=d) (blowup G b)).trans ((liftedTuple G b d).trans
    ((tupleEquiv G).symm.prodCongr (Equiv.refl _)))
  have h := Fintype.card_congr e
  change Fintype.card ((blowup G b).Sample d) = Fintype.card (G.Sample d × (Fin d → Fin b)) at h
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Ordered.card ((blowup G b).cliques_uniform d),Ordered.card (G.cliques_uniform d),Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos d) h

/-- Every balanced blowup of the odd-color complete construction realizes
equality in Theorem 1.8. -/
theorem odd_sharpness {r : ℕ} [NeZero r] (odd : Odd r) (hd : 4 ≤ d) (hr : d ≤ r+1) (b : ℕ) :
    let G := blowup (roundRobin r) b
    ((G.cliques d).card : ℝ) = (r+1).choose d *
      (((G.cliques 2).card : ℝ) / (r+1).choose 2) ^ ((d : ℝ) / 2) := by
  dsimp only
  simp only [blowup_count,roundRobin_count odd,Nat.cast_mul,Nat.cast_pow]
  have pos : 0 < (((r+1).choose 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [mul_div_cancel_left₀ _ pos.ne']
  rw [←rpow_natCast (b:ℝ) 2,←rpow_mul (Nat.cast_nonneg _)]
  rw [show (2 : ℕ) * ((d : ℝ)/2) = (d : ℝ) by push_cast; ring, rpow_natCast]

end
end ColorfulKK.Clique
