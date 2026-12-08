import ColorfulKK.Triangle

namespace ColorfulKK
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
section
variable {Ω T X : Type*} [Fintype Ω] [Fintype T] [Fintype X]

theorem given_le_log_fiber_size (P : Law Ω) (view : Ω→T) (Y : Ω→X) (allow : T→Finset X)
    (n : ℕ) (mem : ∀ a,0<P.mass a → Y a∈allow (view a))
    (size : ∀ a,0<P.mass a → (allow (view a)).card≤n) : given P Y view≤log n := by
  apply (given_le_fiber P view Y allow mem).trans
  calc
    _ ≤ ∑a,P.mass a*log n := by
      apply sum_le_sum
      intro a _
      rcases (P.nonneg a).eq_or_lt with hz|pos
      · simp [←hz]
      · exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem a pos⟩))
          (Nat.cast_le.mpr (size a pos))) pos.le
    _ = _ := by rw [←sum_mul,P.total,one_mul]
end

namespace Triangle
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def available (v : V×V) : Finset (Option (Fin r)) :=
  (univ.image (some : Fin r→Option (Fin r))).erase (G.color v.1 v.2)

private theorem colored_some {c : Option (Fin r)} (present : c.isSome=true) :
    c∈univ.image (some : Fin r→Option (Fin r)) := by
  cases c <;> simp_all

omit [DecidableEq V] in
theorem available_size (x : Ω G) (i j : Fin 3) (ij : i≠j) :
    (available G (G.pair i j x)).card=r-1 := by
  unfold available Graph.pair
  rw [card_erase_of_mem (colored_some (G.colored x ij)),card_image_of_injective _ (Option.some_injective _)]
  simp

theorem colorInfo_zero (P : Law (Ω G)) : colorInfo G P 2=0 := by
  have eq := nats_fibers P (look G 2) (rest G 2) (fun x y=>show
    (rest G 2 x,((none,none) : Option (Fin r)×Option (Fin r)))=(rest G 2 y,(none,none)) ↔ _ from by simp)
  exact sub_eq_zero.mpr eq

theorem colorInfo_one (P : Law (Ω G)) : colorInfo G P 1≤log ((r-1:ℕ):ℝ) := by
  apply given_le_log_fiber_size P (rest G 1) (labels G 1) (fun v=>available G v×ˢ{none}) (r-1)
  · intro x _
    apply mem_product.mpr
    refine ⟨mem_erase.mpr ⟨?_,colored_some (G.colored x (by decide : (0:Fin 3)≠1))⟩,mem_singleton_self _⟩
    exact G.proper_at x (by decide : (0:Fin 3)≠1) (by decide : (0:Fin 3)≠2) (by decide)
  · intro x _
    change ((available G (G.pair 0 2 x))×ˢ({none}:Finset (Option (Fin r)))).card≤_
    simp [available_size G x _ _ (by decide : (0:Fin 3)≠2)]

theorem colorInfo_two (P : Law (Ω G)) : colorInfo G P 0≤log (((r-1)*(r-2):ℕ):ℝ) := by
  apply given_le_log_fiber_size P (rest G 0) (labels G 0) (fun v=>(available G v).offDiag) _
  · intro x _
    have c01 := G.colored x (by decide : (0:Fin 3)≠1)
    have c02 := G.colored x (by decide : (0:Fin 3)≠2)
    apply mem_offDiag.mpr
    refine ⟨mem_erase.mpr ⟨?_,colored_some c01⟩,mem_erase.mpr ⟨?_,colored_some c02⟩,?_⟩
    · change G.edgeColor 0 1 x≠G.edgeColor 1 2 x
      rw [G.edgeColor_comm 0 1]
      exact G.proper_at x (by decide) (by decide) (by decide)
    · change G.edgeColor 0 2 x≠G.edgeColor 1 2 x
      rw [G.edgeColor_comm 0 2,G.edgeColor_comm 1 2]
      exact G.proper_at x (by decide) (by decide) (by decide)
    · exact G.proper_at x (by decide : (0:Fin 3)≠1) (by decide : (0:Fin 3)≠2) (by decide)
  · intro x _
    change (available G (G.pair 1 2 x)).offDiag.card≤_
    rw [offDiag_card,available_size G x 1 2 (by decide),show r-2=(r-1)-1 by omega]
    simp only [Nat.mul_sub,Nat.mul_one,le_refl]

end Triangle
end
end ColorfulKK
