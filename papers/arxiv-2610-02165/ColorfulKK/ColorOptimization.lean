import ColorfulKK.ColorGroups

namespace ColorfulKK.ColorSizes
open Finset Real CliquePowers CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

private theorem group_mass {U : Type*} [Fintype U] (P : Law U) (X : U→Option (Fin r)) (u v : Fin r) (uv : u≠v) :
    let L := push P (group u v ∘ X)
    L.mass 0=(push P X).mass (some u) ∧ L.mass 1=(push P X).mass (some v) := by
  constructor <;> simp only [push_mass] <;> apply sum_congr rfl <;> intro a _
  all_goals by_cases eq : X a=some u <;> by_cases ev : X a=some v <;> simp_all [group]

private theorem cap_average (L : Law (Fin 3)) (h0 : L.mass 0≤1/3) (h1 : L.mass 1≤1/3)
    (f : Fin 3→ℝ) (a : f 2≤f 0) (b : f 2≤f 1) :
    3*(∑i,L.mass i*f i)≤f 0+f 1+f 2 := by
  have sum := L.total
  simp only [Fin.sum_univ_three] at sum ⊢
  have e0 := mul_nonpos_of_nonpos_of_nonneg (show 3*L.mass 0-1≤0 by linarith) (sub_nonneg.mpr a)
  have e1 := mul_nonpos_of_nonpos_of_nonneg (show 3*L.mass 1-1≤0 by linarith) (sub_nonneg.mpr b)
  linear_combination (norm := (ring_nf; norm_num)) e0+e1+3*f 2*sum

theorem group_entropy (u v : Fin r) (uv : u≠v) (P : Law (Triangle.Ω G)) (sym : G.Symmetric P)
    (big0 : count G u v 2≤count G u v 0) (big1 : count G u v 2≤count G u v 1) :
    0<count G u v 2 ∧ 3*nats (push P (G.pair 0 1))≤3*log 3+∑j : Fin 3,log (2*(count G u v j:ℝ)) := by
  let X := G.pair (k:=3) 0 1
  let C := group u v ∘ G.edgeColor (k:=3) 0 1
  let L := push P C
  let f (j : Fin 3) := log (2*(count G u v j:ℝ))
  have gm := group_mass P (G.edgeColor 0 1) u v uv
  have l0 : L.mass 0≤1/3 := gm.1.trans_le (color_cap G P sym u)
  have l1 : L.mass 1≤1/3 := gm.2.trans_le (color_cap G P sym v)
  have sum := L.total
  rw [Fin.sum_univ_three] at sum
  have pos : 0<L.mass 2 := by linarith
  obtain ⟨a,eq,_⟩ := (push_mass_pos_iff ..).mp pos
  have mem := pair_member G u v a
  change X a∈pairs G u v (C a) at mem
  rw [eq] at mem
  have cp : 0<count G u v 2 := by
    have h := (card_pos.mpr ⟨_,mem⟩).trans_le (pairs_bound G u v 2)
    omega
  refine ⟨cp,?_⟩
  have avg := given_le_fiber P C X (pairs G u v) (fun a _=>pair_member G u v a)
  have term (a : Triangle.Ω G) : log ((pairs G u v (C a)).card:ℝ)≤f (C a) := by
    apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨X a,pair_member G u v a⟩))
    exact_mod_cast pairs_bound G u v (C a)
  have bound := avg.trans (sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (term a) (P.nonneg a)))
  rw [←push_expect P C f] at bound
  have entL : nats L≤log 3 := by
    have h := support_bound L
    apply h.1.trans
    apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty L)))
    exact_mod_cast (show (support L).card≤3 by simpa using card_le_univ (support L))
  have it : nats (push P (fun a=>(C a,X a)))=nats (push P X) := by
    let F (p : V×V) := (group u v (G.color p.1 p.2),p)
    rw [←nats_push_inj (push P X) F (fun _ _ e=>congrArg Prod.snd e),push_comp]
    rfl
  rw [given,it] at bound
  have min2 : 0<(2:ℝ)*count G u v 2 := by exact mul_pos (by norm_num) (Nat.cast_pos.mpr cp)
  have cap := cap_average L l0 l1 f (log_le_log min2 (by exact_mod_cast Nat.mul_le_mul_left 2 big0))
    (log_le_log min2 (by exact_mod_cast Nat.mul_le_mul_left 2 big1))
  change nats (push P X)-nats L≤∑j,L.mass j*f j at bound
  change 3*nats (push P X)≤3*log 3+∑j,f j
  rw [Fin.sum_univ_three]
  linarith

end
end ColorfulKK.ColorSizes
