import EntropyTuran.Tents.CutProduct

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {c i : ℕ} {G : Finset (Finset V)}

abbrev Cutoffs (i N : ℕ) := {T : Finset (Fin N) // (∃ m ∈ T,m.val=0) ∧ T.card=i+1}

/-- Uniform support-multiplicity hypothesis on all cutoff forests in a host. -/
def CutMultiplicity (G : Finset (Finset V)) (c i a : ℕ) : Prop :=
  ∀ (N : ℕ) (z : CutVertex c N → V), (univ.filter (fun T : Cutoffs i N =>
    PartialHom (cutForest T.val T.prop.1 T.prop.2).face G z)).card ≤ a

omit [Fintype V] in
theorem free_cutMultiplicity (uni : Uniform G (c+i+1)) (free : TwoTentFree G (c+i+1)) :
    CutMultiplicity G c i 1 := fun _ z =>
  cut_disjoint_cap uni free Subtype.val Subtype.val_injective _ _ z

/-- Restrict the finite sum in (7.2) to the box of the first i positive
gaps at most L. Choosing N=iL+1 leaves at least one final position. -/
theorem cut_rectangle (P : Law (Ordered G (c+i+1))) (symm : Spectral.Symmetric P)
    {a : ℕ} (ha : 0 < a) (cap : CutMultiplicity G c i a) (L : ℕ) (hp : 0 < L) :
    (∏ j : Fin i, ∑ t ∈ range L,(ratio P (j.val+1)/ratio P (i+1))^(t+1)) ≤ a := by
  let N := i*L+1
  letI : Nonempty (Fin L) := ⟨⟨0,hp⟩⟩
  let I := Fin i → Fin L
  let δ (d : I) (j : ℕ) := if h : j < i then (d ⟨j,h⟩).val+1 else 1
  have pos (d : I) (j : ℕ) : 0 < δ d j := by simp [δ]; split <;> omega
  have room (d : I) : start (δ d) i < N := by
    have bound : (∑ j ∈ range i,δ d j) ≤ ∑ _j ∈ range i,L :=
      sum_le_sum (fun j hj => by
        have lt := mem_range.mp hj
        simp only [δ,dif_pos lt]
        exact Nat.succ_le_of_lt (d ⟨j,lt⟩).isLt)
    simpa [N,start] using Nat.lt_succ_of_le bound
  let T (d : I) := cutsOf (δ d) (pos d) (room d)
  let lift (d : I) : Cutoffs i N := ⟨T d,cuts_first ..,cuts_count ..⟩
  have inj : Function.Injective lift := by
    intro d e eq
    have recover := cuts_recover (pos d) (pos e) (room d) (room e) (congrArg Subtype.val eq)
    funext j
    apply Fin.ext
    have eq' := recover j j.isLt
    simpa [δ,j.isLt] using eq'
  have localCap (z : CutVertex c N → V) :
      (univ.filter (fun j : I => PartialHom (cutForest (T j) (lift j).prop.1 (lift j).prop.2).face G z)).card ≤ a := by
    apply le_trans _ (cap N z)
    apply card_le_card_of_injOn lift
    · exact fun j h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · exact inj.injOn
  have h := cut_mixture P symm T (fun d => (lift d).prop.1) (fun d => (lift d).prop.2) ha localCap
  let U := faceEntropy P c + (N:ℝ) * increment P (c+1)
  have rel := (div_le_iff₀ (exp_pos U)).mpr h
  rw [div_eq_mul_inv,sum_mul] at rel
  let q (j : Fin i) := ratio P (j.val+1)/ratio P (i+1)
  have terms (d : I) : exp (cutEntropy P (T d)) * (exp U)⁻¹ = ∏ j : Fin i,(q j)^((d j).val+1) := by
    rw [←div_eq_mul_inv,←exp_sub,cut_product P (δ d) (pos d) (room d)]
    rw [←Fin.prod_univ_eq_prod_range (fun j => (ratio P (j+1)/ratio P (i+1))^(δ d j)) i]
    simp [q,δ]
  simp only [terms] at rel
  have expand := prod_univ_sum (fun _ : Fin i => (univ : Finset (Fin L)))
    (fun j (t : Fin L) => (q j)^(t.val+1))
  simp only [Fintype.piFinset_univ] at expand
  rw [←expand] at rel
  have sum_eq (j : Fin i) := Fin.sum_univ_eq_sum_range (fun t => (q j)^(t+1)) L
  simp only [sum_eq] at rel
  exact rel

end
end EntropyTuran.Tents
