import KKEntropy.Joints.ColoredCritical

namespace KKEntropy.Joints.Configuration
open Finset Real
open scoped Classical
noncomputable section
variable {F P L : Type*} [Field F] [Fintype P] [Fintype L] {d : ℕ} (C : Configuration F P L d)

private def freq (S : Finset P) (l : L) := (S.filter fun p => l∈C.star p).card

omit [Fintype P] [Fintype L] in
private theorem freq_pos (S : Finset P) (l : L) : 0<C.freq S l ↔ l∈C.linesOn S := by
  simp [freq,card_pos,filter_nonempty_iff]

omit [Fintype L] in
private theorem freq_compl (S : Finset P) (l : L) :
    C.freq S l + C.freq Sᶜ l=(C.linePoints l).card := by
  have eq (T : Finset P) : T.filter (fun p => l∈C.star p)= (C.linePoints l).filter (fun p => p∈T) := by
    ext p; simp [and_comm]
  simp only [freq,eq,mem_compl,card_filter_add_card_filter_not]

omit [Fintype P] in
private theorem fee_mass (w : L→ℝ) {b : ℝ} (row : ∀p, ∑ i,w (C.pick p i)=b) (S : Finset P) :
    (∑ l, w l*C.freq S l)=b*S.card := by
  have eq (l : L) : w l*C.freq S l=∑ p∈S,if l∈C.star p then w l else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
  simp_rw [eq]; rw [sum_comm]
  have atP (p : P) : (∑ l,if l∈C.star p then w l else 0)=b := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,star,sum_image (fun _ _ _ _ h => C.pick_injective p h)]
    exact row p
  simp only [atP,sum_const,nsmul_eq_mul,mul_comm b]

/-- The weighted form of the balancing equation. A color may be given its
own line cost while each point has the same combined cost of incident lines. -/
theorem exists_balanced_cost [Nonempty P] (w : L→ℝ) (nn : ∀l,0≤w l) {b : ℝ}
    (row : ∀ p,∑ i,w (C.pick p i)=b) (crit : C.CriticalCost w) (used : C.linesOn univ=univ) :
    ∃ z : P → ℝ, (∀ p,0<z p) ∧ ∀ p,∑ i, w (C.pick p i)*C.beta z p i =
      (∑ l,w l)/(Fintype.card P) := by
  classical
  let K (l : L) := w l*(C.lineWeight l:ℝ)
  let cost := ∑ l,w l
  let theta := cost/Fintype.card P
  have pp : (0:ℝ)<Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have live (l : L) := (C.linePoints_nonempty_iff l).mpr (used ▸ mem_univ l)
  have eq (l : L) : (C.lineWeight l:ℝ)+1=(C.linePoints l).card := by
    exact_mod_cast Nat.sub_add_cancel (card_pos.mpr (live l))
  have total : (∑ l,K l)=(b-theta)*Fintype.card P := by
    have h := C.fee_mass w row univ
    change (∑ l,w l*(C.linePoints l).card)=_ at h
    simp_rw [←eq,mul_add,mul_one] at h
    rw [sum_add_distrib,card_univ] at h
    dsimp only [theta,cost,K]
    rw [sub_mul,div_mul_cancel₀ _ pp.ne']
    linarith only [h]
  have cuts (T : Finset P) (ne : T.Nonempty) (proper : T≠univ) :
      (b-theta)*T.card < ∑ l∈Balance.touched C.linePoints T,K l := by
    let A := C.linesOn T
    let B := C.linesOn Tᶜ
    have one (l : L) : C.freq T l+(if l∈B then 1 else 0) ≤ (if l∈A then C.lineWeight l else 0)+1 := by
      by_cases ht : l∈A
      · rw [if_pos ht]
        have size := Nat.sub_add_cancel (card_pos.mpr (live l))
        change _≤(C.linePoints l).card-1+1
        rw [size,←C.freq_compl T l]
        by_cases hb : l∈B
        · rw [if_pos hb]; have := (C.freq_pos _ _).mpr hb; omega
        · simp [hb]
      · have zero := Nat.eq_zero_of_not_pos (fun p => ht ((C.freq_pos _ _).mp p))
        rw [if_neg ht,zero]; split <;> omega
    have single (l : L) : w l*C.freq T l+(if l∈B then w l else 0) ≤
        (if l∈A then K l else 0)+w l := by
      have le := mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).2 (one l)) (nn l)
      split_ifs at le ⊢ <;> simpa [K,mul_add] using le
    have all := sum_le_sum (s:=univ) (fun l _ => single l)
    rw [sum_add_distrib,sum_add_distrib,C.fee_mass w row T,←sum_filter,←sum_filter] at all
    simp only [filter_mem_eq_inter,univ_inter] at all
    have prop := crit Tᶜ
      (nonempty_iff_ne_empty.mpr (fun eq => proper ((compl_eq_empty_iff T).mp eq)))
      ((compl_ne_univ_iff_nonempty T).mpr ne)
    change theta*Tᶜ.card < ∑l∈B,w l at prop
    have card : T.card+Tᶜ.card=Fintype.card P := by simp
    have part : theta*T.card+theta*Tᶜ.card=cost := by
      rw [←mul_add,←Nat.cast_add,card,div_mul_cancel₀ _ pp.ne']
    rw [C.touched_linePoints]
    change _<∑l∈A,K l
    change _≤_+cost at all
    nlinarith only [all,prop,part]
  obtain ⟨z,hz,bal⟩ := Balance.exists_weights C.linePoints live K (fun l => mul_nonneg (nn l) (Nat.cast_nonneg _))
    _ total cuts
  refine ⟨z,hz,fun p => ?_⟩
  have h := bal p
  have se : univ.filter (fun l => p∈C.linePoints l)=C.star p := by ext l; simp
  rw [se,star,sum_image (fun i _ j _ eq => C.pick_injective p eq)] at h
  simp only [beta,mul_sub,mul_one,sum_sub_distrib,row]
  dsimp only [K] at h
  simp only [mul_div_assoc,mul_assoc] at h ⊢
  linarith only [h]

end
end KKEntropy.Joints.Configuration
