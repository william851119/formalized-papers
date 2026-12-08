import ColorfulKK.CliqueSupport

namespace ColorfulKK.Clique
open CliquePowers.Entropy EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r d k : ℕ} (G : Graph V r)

/-- Colors occurring on the omitted edge in a positive completion of the
observed vertices. -/
def available (P : Law (Tuple V k)) (i j : Fin k)
    (w : ↥(univ.erase i : Finset (Fin k)) → V) : Finset (Option (Fin r)) :=
  (univ.filter (fun x => 0 < P.mass x ∧ rest i x = w)).image (shade G i j)

theorem mem_available {P : Law (Tuple V k)} {i j : Fin k} {x : Tuple V k}
    (hx : 0 < P.mass x) : shade G i j x ∈ available G P i j (rest i x) :=
  mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx, rfl⟩, rfl⟩

theorem available_card {P : Law (Tuple V k)} (valid : Supported G P) {i j : Fin k}
    (ij : i ≠ j) {x : Tuple V k} (hx : 0 < P.mass x) :
    (available G P i j (rest i x)).card ≤ r + 2 - k := by
  let others := (univ.erase i).erase j
  let used := others.image (fun l => G.color (x j) (x l))
  have outside {l} (hl : l ∈ others) : l ≠ i ∧ l ≠ j :=
    ⟨(mem_erase.mp (mem_erase.mp hl).2).1, (mem_erase.mp hl).1⟩
  have count : used.card = k - 2 := by
    have inj : Set.InjOn (fun l => G.color (x j) (x l)) others := by
      intro a ha b hb e
      by_contra ab
      exact valid.proper x hx j a b (outside ha).2.symm (outside hb).2.symm ab e
    rw [show used.card = others.card from card_image_of_injOn inj]
    simp [others, card_erase_of_mem, ij.symm, Nat.sub_sub]
  have some_color {a b : Fin k} (ab : a ≠ b) {y : Tuple V k} (hy : 0 < P.mass y) :
      G.color (y a) (y b) ≠ none := by
    intro hn
    simpa [hn] using valid.colored y hy a b ab
  have noNone : none ∉ used := by
    rintro hn
    obtain ⟨l,hl,e⟩ := mem_image.mp hn
    exact some_color (outside hl).2.symm hx e
  have disj : Disjoint (available G P i j (rest i x)) (insert none used) := by
    apply disjoint_left.mpr
    intro c hc hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    obtain ⟨py,ey⟩ := (mem_filter.mp hy).2
    rcases mem_insert.mp hb with hn | hu
    · exact some_color ij.symm py hn
    · obtain ⟨l,hl,e⟩ := mem_image.mp hu
      have jl := (outside hl).2.symm
      have li := (outside hl).1
      rw [← rest_eq_at ij.symm ey, ← rest_eq_at li ey] at e
      exact valid.proper y py j l i jl ij.symm li e
  have bound := card_le_univ ((available G P i j (rest i x)) ∪ insert none used)
  rw [card_union_of_disjoint disj, card_insert_of_notMem noNone, count,
    Fintype.card_option, Fintype.card_fin] at bound
  omega

theorem color_entropy_le {P : Law (Tuple V k)} (valid : Supported G P) {i j : Fin k}
    (ij : i ≠ j) :
    given P (shade G i j) (rest i) ≤ log (r + 2 - k : ℕ) := by
  have bound := given_le_fiber P (rest i) (shade G i j) (available G P i j)
    (fun _ h => mem_available G h)
  apply bound.trans
  calc
    _ ≤ ∑ x, P.mass x * log (r + 2 - k : ℕ) := by
      apply sum_le_sum
      intro x _
      rcases (P.nonneg x).eq_or_lt with hz|hx
      · simp [←hz]
      · have pos := card_pos.mpr ⟨_, mem_available (i := i) (j := j) G hx⟩
        exact mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast pos)
          (by exact_mod_cast available_card G valid ij hx)) hx.le
    _ = _ := by rw [←sum_mul, P.total, one_mul]

/-- Claim 5.4 before identifying the entropies related by symmetry. -/
theorem resampling_entropies {P : Law (Tuple V k)} (valid : Supported G P) {i j : Fin k}
    (ij : i ≠ j) :
    nats (vertexResample P i) - nats P = given P (fun x => x i) (rest i) ∧
    given P (fun x => x i) (rest i) - log (r + 2 - k : ℕ) ≤
      nats (colorResample G P i j) - nats P := by
  have inj : Function.Injective (fun x : Tuple V k => ((rest i x, shade G i j x), x i)) :=
    fun _ _ e => rest_vertex_injective i (congrArg (fun z => (z.1.1,z.2)) e)
  constructor
  · rw [vertexResample, resample_entropy]; ring
  · have bound := color_entropy_le G valid ij
    unfold colorResample
    rw [resample_entropy]
    simp only [given, nats_push_inj _ _ (rest_vertex_injective i), nats_push_inj _ _ inj] at *
    linarith

end
end ColorfulKK.Clique
