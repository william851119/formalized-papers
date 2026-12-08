import EvenDegeneracy.Recurrence

namespace EvenDegeneracy.Recurrence
open Filter Finset Real
open scoped Topology
noncomputable section

/-- Candidate sizes of the two surviving graphs in Section 5.3. -/
def sizeWindow (n : ℕ) (w : ℝ) : Finset ℕ :=
  (range (n+1)).filter (fun j => |(j:ℝ)-(n:ℝ)/4| ≤ w)

/-- The maximum in (5.5) is taken over integer sizes. The width is o(n). -/
def WindowRecurrence (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ K : ℝ, 0<K ∧ ∃ w : ℕ → ℝ, Tendsto (fun n : ℕ => w n/n) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∃ h : (sizeWindow n (w n)).Nonempty,
      (1-exp (-(K*(n:ℝ)^a)))*
        (1-((sizeWindow n (w n)).sup' h (fun j => f j^2))) ≤ 1-f n

theorem quarter_of_window {f : ℕ → ℝ} {a : ℝ} (rec : WindowRecurrence f a) : QuarterRecurrence f a := by
  classical
  obtain ⟨K,hK,w,thin,step⟩ := rec
  let W (n : ℕ) := sizeWindow n (w n)
  let g (n : ℕ) := if h : (W n).Nonempty then
    Classical.choose ((W n).exists_max_image (fun j => f j^2) h) else 0
  have chosen (n) (h : (W n).Nonempty) :
      g n ∈ W n ∧ ∀ j∈W n, f j^2≤f (g n)^2 := by
    dsimp only [g]
    rw [dif_pos h]
    exact Classical.choose_spec ((W n).exists_max_image (fun j => f j^2) h)
  refine ⟨K,hK,g,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [step,thin.eventually_lt_const hε,eventually_ge_atTop 1] with n hn hw hpos
    obtain ⟨h,_⟩ := hn
    have mem := (mem_filter.mp (chosen n h).1).2
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change |(g n:ℝ)-(n:ℝ)/4|≤w n at mem
    rw [Real.dist_eq,show (g n:ℝ)/n-1/4=((g n:ℝ)-(n:ℝ)/4)/n by field_simp,
      abs_div,abs_of_pos np]
    exact (div_le_div_of_nonneg_right mem np.le).trans_lt hw
  · filter_upwards [step] with n hn
    obtain ⟨h,bound⟩ := hn
    have eq : (W n).sup' h (fun j => f j^2)=f (g n)^2 := by
      exact le_antisymm (sup'_le h _ (chosen n h).2) (le_sup' (fun j => f j^2) (chosen n h).1)
    rwa [←eq]

end
end EvenDegeneracy.Recurrence
