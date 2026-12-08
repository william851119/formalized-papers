import KKEntropy.MarkedLabels

namespace KKEntropy.Questions
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V J : Type*} [DecidableEq V] [Fintype V] [Fintype J]
variable {A : Finset (Finset V)} {a b : ℕ}

/-- Shearer's inequality for the chosen labelings, with a separate edge family
for each coordinate restriction. -/
theorem marked_shearer (M : Marking A a b) (ne : A.Nonempty)
    (S : J → Finset (Fin (a+b))) (H : J → Finset (Finset V)) (k : ℕ)
    (cover : ∀ i,k≤(univ.filter (fun j => i∈S j)).card)
    (un : ∀ j E, E∈H j → E.card=(S j).card)
    (edge : ∀ j z, (S j).image (M.word z) ∈ H j) :
    (A.card*(a.factorial*b.factorial))^k ≤ ∏ j,((H j).card*(S j).card.factorial) := by
  classical
  have cp : 0<Fintype.card M.Label := by rw [M.card_label]; positivity [card_pos.mpr ne,Nat.factorial_pos]
  have nz : (univ : Finset M.Label).Nonempty := univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp cp)
  let P := draw _ nz
  let X (z : ↥(univ : Finset M.Label)) := M.word z.val
  have h := theorem2_4 P X S k cover
  have ent : nats (push P X)=log (A.card*(a.factorial*b.factorial):ℕ) := by
    rw [nats_push_inj P X (M.label_injective.comp Subtype.val_injective),draw_nats,card_univ,M.card_label]
  rw [ent] at h
  have each (j : J) := restricted_edge_bound P X (fun z => M.injective_word z.val)
    (S j) rfl (H j) (un j) (fun z => edge j z.val)
  have bound := h.trans (sum_le_sum (fun j _ => each j))
  have hp (j : J) : 0<((H j).card*(S j).card.factorial:ℕ) := by
    obtain ⟨z,_⟩ := nz
    exact Nat.mul_pos (card_pos.mpr ⟨_,edge j z⟩) (Nat.factorial_pos _)
  have gp : 0<A.card*(a.factorial*b.factorial) := by rwa [←M.card_label]
  have lhs : 0<((A.card*(a.factorial*b.factorial):ℕ):ℝ)^k := pow_pos (Nat.cast_pos.mpr gp) k
  have rhs : 0<∏ j,(((H j).card*(S j).card.factorial:ℕ):ℝ) := prod_pos fun j _ => Nat.cast_pos.mpr (hp j)
  have real := (log_le_log_iff lhs rhs).mp (by
    rw [log_pow,log_prod (fun j _ => (Nat.cast_pos.mpr (hp j)).ne')]
    exact bound)
  exact_mod_cast real

end
end KKEntropy.Questions
