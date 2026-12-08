import EntropyTuran.Extremal.Collisions
import EntropyTuran.Extremal.Box
import EntropyTuran.Extremal.Sampling

namespace EntropyTuran.Extremal
open Finset Function Filter CliquePowers
open scoped Classical Topology
noncomputable section

variable {k m n q : ℕ}

/-- Probability that m uniformly sampled vertices, with replacement, induce T. -/
def templateProb (k : ℕ) (T : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n))) : ℝ :=
  mean (fun x : Fin m → Fin n=> if pullback G k x=T then 1 else 0)

theorem templateProb_nonneg (k : ℕ) (T : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n))) :
    0≤templateProb k T G := mean_nonneg (fun x=>by split <;> norm_num)

private theorem embeds_of_box {A : Finset (Finset (Fin q))} {T : Finset (Finset (Fin m))}
    {G : Finset (Finset (Fin n))} (au : Uniform A k) (tu : Uniform T k) (h : Fin q → Fin m)
    (hh : ∀E∈A,E.image h∈T) (g : Fin m → Fin (q+1) → Fin n) (inj : Injective (uncurry g))
    (all : ∀a : Fin m → Fin (q+1), pullback G k (fun i=>g i (a i))=T) : Embeds A G := by
  let f (j : Fin q) := g (h j) j.castSucc
  have fi : Injective f := by
    intro a b eq
    have p : (h a,a.castSucc)=(h b,b.castSucc) := inj eq
    exact Fin.castSucc_injective _ (congrArg Prod.snd p)
  refine ⟨⟨f,fi⟩,?_⟩
  intro E he
  have into := hh E he
  have ei := card_image_iff.mp ((tu _ into).trans (au E he).symm)
  let c (i : Fin m) : Fin (q+1) := if h' : ∃j∈E,h j=i then (Classical.choose h').castSucc else 0
  have same (j : Fin q) (hj : j∈E) : c (h j)=j.castSucc := by
    have some : ∃j'∈E,h j'=h j := ⟨j,hj,rfl⟩
    dsimp only [c]
    rw [dif_pos some]
    exact congrArg Fin.castSucc (ei (Classical.choose_spec some).1 hj (Classical.choose_spec some).2)
  have sampled : E.image h∈pullback G k (fun i=>g i (c i)) := by rw [all]; exact into
  have ok := (mem_filter.mp sampled).2
  have agree : E.image f = (E.image h).image (fun i=>g i (c i)) := by
    rw [image_image]
    exact image_congr (fun j hj=>by simp [f,same j hj])
  exact agree ▸ ok

/-- A homomorphism of a forbidden graph into the template forces a repeated
sampled vertex in every complete box of side q+1, where q is the forbidden order. -/
theorem template_power_bound {F : Family} {A : Finset (Finset (Fin q))} (forbid : F q A)
    (au : Uniform A k) {T : Finset (Finset (Fin m))} (tu : Uniform T k) (hom : Hom A T)
    {G : Finset (Finset (Fin n))} (free : Free F G) (npos : 0<n) :
    (templateProb k T G)^((q+1)^m) ≤ ((m:ℝ)*(q+1))^2 / n := by
  haveI : NeZero n := ⟨npos.ne'⟩
  let R (x : Fin m → Fin n) : ℝ := if pullback G k x=T then 1 else 0
  obtain ⟨h,hh⟩ := hom
  have per (g : Fin m → Fin (q+1) → Fin n) : box R g ≤ repeats (uncurry g) := by
    by_cases all : ∀a : Fin m → Fin (q+1),pullback G k (fun i=>g i (a i))=T
    · have no : ¬Injective (uncurry g) := fun inj=>free q A forbid (embeds_of_box au tu h hh g inj all)
      simp [box,R,repeats,all,no]
    · obtain ⟨a,ha⟩ := not_forall.mp all
      have z : box R g=0 := prod_eq_zero (mem_univ a) (by simpa [R] using ha)
      rw [z]
      unfold repeats
      split <;> norm_num
  calc
    _ ≤ mean (box (t:=q+1) R) := box_density m (q+1) R (fun x=>by dsimp [R]; split <;> norm_num)
    _ ≤ mean (fun g : Fin m → Fin (q+1) → Fin n=>repeats (uncurry g)) := mean_mono per
    _ = mean (repeats (I:=Fin m × Fin (q+1)) (V:=Fin n)) :=
      mean_equiv (Equiv.curry (Fin m) (Fin (q+1)) (Fin n)).symm repeats
    _ ≤ _ := by simpa using (collision_bound (I:=Fin m × Fin (q+1)) (V:=Fin n))

/-- For a fixed bad template its density tends uniformly to zero over all
forbidden-free hosts. The forbidden family itself can be infinite. -/
theorem bad_template_rare {F : Family} (uniform : ∀q A,F q A → Uniform A k)
    {T : Finset (Finset (Fin m))} (tu : Uniform T k) (bad : ¬HomFree F T) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n in atTop, ∀ G : Finset (Finset (Fin n)), Free F G → templateProb k T G ≤ ε := by
  obtain ⟨q,A,ha,hom⟩ : ∃q A,F q A ∧ Hom A T := by simpa [HomFree] using bad
  let s := (q+1)^m
  let C := ((m:ℝ)*(q+1))^2
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε^s)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  intro G free
  have npos : 0<n := (le_max_left 1 N).trans hn
  have p : 0<ε^s := pow_pos ep _
  have lt : C < (n:ℝ)*ε^s := (div_lt_iff₀ p).mp (hN.trans_le (by exact_mod_cast (le_max_right 1 N).trans hn))
  have small : C/(n:ℝ) < ε^s := (div_lt_iff₀ (Nat.cast_pos.mpr npos)).mpr (by linarith)
  by_contra! big
  have le := template_power_bound ha (uniform q A ha) tu hom free npos
  exact (not_lt_of_ge (pow_le_pow_left₀ ep.le big.le s)) (le.trans_lt small)

end
end EntropyTuran.Extremal
