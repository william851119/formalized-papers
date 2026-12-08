import EvenDegeneracy.UWCertificates

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s N Q : ℕ}

omit [Fintype V] in
theorem star_internal_disjoint {v : V} {S T : Finset V} (off : v∉S) :
    Disjoint (star v T) (potentialWithin S) := by
  apply disjoint_left.mpr
  intro e hs hi
  obtain ⟨x,_,ex⟩ := (mem_star ..).mp hs
  obtain ⟨u,hu,w,hw,ew⟩ := (mem_between ..).mp hi
  rcases Sym2.eq_iff.mp (ex.symm.trans ew) with h|h
  · exact off (h.1.symm ▸ hu)
  · exact off (h.1.symm ▸ hw)

namespace Grid
variable (D : Grid V s N Q)

def sigma := potentialWithin D.W ∪ between (univ \ D.W) D.reserve
def eta := min (min s D.reserve.card) (potentialWithin D.reserve).card

/-- Finite strength of Claim 4.5, including an attempted last visit. -/
theorem claim4_5 :
    ∃ e : Fin (Fintype.card D.Key) ≃ D.Key, Transformed (min s D.reserve.card)
      (fun i=>D.original (e i)) := by
  apply transformed_of_differences _ _ D.cert D.next (fun k=>Q-D.start k) (fun k=>if D.Later k then 1 else 0)
  · intro j k hn
    unfold next at hn
    split at hn
    · rename_i h
      obtain rfl := Option.some.inj hn
      change Q-(D.start j+s)<Q-D.start j
      have := D.hs; have := h.1; omega
    · contradiction
  · exact D.nested
  · intro k; rw [D.difference_eq]; exact D.cert_inside k
  · intro k; exact_mod_cast D.cert_card k
  · intro j k ne le
    rw [D.difference_eq]
    exact D.cert_separate j k ne (by intro hj; by_contra hk; simp [hj,hk] at le)

abbrev Index (P : Finset V) := Option (P ⊕ D.Key)

def sourceRow (P : Finset V) : D.Index P → Finset (Pair V)
  | none => D.sigma
  | some (.inl u) => star u.val D.reserve
  | some (.inr k) => D.original k

private def nextRow (P : Finset V) : D.Index P → Option (D.Index P)
  | some (.inr k) => (D.next k).map (fun l=>some (.inr l))
  | _ => none

private def certificate (P : Finset V) : D.Index P → Finset (Pair V)
  | none => potentialWithin D.reserve
  | some (.inl u) => star u.val D.reserve
  | some (.inr k) => D.cert k

private def tier (P : Finset V) : D.Index P → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr k) => if D.Later k then 3 else 2

private theorem redRow (P : Finset V) (k : D.Key) :
    rowDifference (D.nextRow P) (D.sourceRow P) (some (.inr k)) = D.difference k := by
  rw [←D.difference_eq]
  cases h : D.next k <;> simp [rowDifference,nextRow,sourceRow,h]

omit [Fintype V] in
private theorem diff_internal (k : D.Key) : D.difference k⊆potentialWithin D.W := by
  intro e he
  have mem : e∈star (D.center k) D.W := by
    by_cases h : D.Later k
    · rw [difference,if_pos h] at he
      exact star_mono (filter_subset _ _) he
    · rw [difference,if_neg h] at he
      exact star_mono (filter_subset _ _) he
  obtain ⟨x,hx,eq⟩ := (mem_star ..).mp mem
  exact (mem_between ..).mpr ⟨D.center k,k.property.1,x,hx,eq⟩

private theorem cert_separation (P : Finset V) (disj : Disjoint P D.W)
    (i j : D.Index P) (ne : i≠j) (le : D.tier P i≤D.tier P j) :
    Disjoint (D.certificate P i) (rowDifference (D.nextRow P) (D.sourceRow P) j) := by
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j =>
      cases j with
      | inl u => exact (star_internal_disjoint (fun hx=>disjoint_left.mp disj u.property (D.reserve_sub hx))).symm
      | inr k =>
        rw [D.redRow]
        by_cases h : D.Later k <;>
          simpa [difference,original,h,certificate] using
            (star_internal_disjoint (S:=D.reserve) (T:=if D.Later k then D.slice (D.start k) else D.alive (D.start k))
              (D.center_not_reserve k)).symm
  | some i =>
    cases i with
    | inl u =>
      cases j with
      | none => simp [tier] at le
      | some j =>
        cases j with
        | inl v =>
          apply stars_separate
          · intro eq; exact (ne (congrArg (fun x:P=>some (Sum.inl x)) (Subtype.ext eq))).elim
          · exact fun _ hx => False.elim (disjoint_left.mp disj v.property (D.reserve_sub hx))
        | inr k =>
          rw [D.redRow]
          exact (star_internal_disjoint (disjoint_left.mp disj u.property)).mono_right (D.diff_internal k)
    | inr k =>
      cases j with
      | none => by_cases h : D.Later k <;> simp [tier,h] at le
      | some j =>
        cases j with
        | inl u => by_cases h : D.Later k <;> simp [tier,h] at le
        | inr l =>
          rw [D.redRow]
          apply D.cert_separate k l (fun eq=>ne (eq ▸ rfl))
          intro hk
          by_contra hl; simp [tier,hk,hl] at le

/-- Lemma 4.4. The source rows indexed by all the actual parity queries on Σ have a
transformed ordering of finite strength η, for any prefix of principal queries. -/
theorem lemma4_4 (P : Finset V) (disj : Disjoint P D.W) :
    ∃ e : Fin (Fintype.card (D.Index P)) ≃ D.Index P,
      Transformed (D.eta:ℝ) (fun i=>D.sourceRow P (e i)) := by
  let rank : D.Index P → ℕ := fun i=>match i with
    | some (.inr k) => Q-D.start k
    | _ => 0
  apply transformed_of_differences _ _ (D.certificate P) (D.nextRow P) rank (D.tier P)
  · intro i j h
    obtain _|(_|k) := i <;> simp only [nextRow,reduceCtorEq] at h
    obtain ⟨l,hl,eq⟩ := Option.map_eq_some_iff.mp h
    subst j
    unfold next at hl
    split at hl
    · rename_i lt
      obtain rfl := Option.some.inj hl
      change Q-(D.start k+s)<Q-D.start k
      have := lt.1; have := D.hs; omega
    · contradiction
  · intro i j h
    obtain _|(_|k) := i <;> simp only [nextRow,reduceCtorEq] at h
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
    exact D.nested _ _ hl
  · rintro (_|(_|k))
    · intro e he
      obtain ⟨u,hu,v,hv,eq⟩ := (mem_between ..).mp he
      exact mem_union_left _ ((mem_between ..).mpr ⟨u,D.reserve_sub hu,v,D.reserve_sub hv,eq⟩)
    · exact fun _ h=>h
    · rw [D.redRow]; exact D.cert_inside k
  · intro i; apply Nat.cast_le.mpr
    obtain _|(u|k) := i
    · exact min_le_right ..
    · change D.eta≤(star u.val D.reserve).card
      rw [star_card,erase_eq_of_notMem (fun h=>disjoint_left.mp disj u.property (D.reserve_sub h))]
      exact (min_le_left ..).trans (min_le_right ..)
    · exact (min_le_left ..).trans (D.cert_card k)
  · exact D.cert_separation P disj

end Grid
end
end EvenDegeneracy.UW
