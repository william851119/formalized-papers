import CliquePowers.EntropyCondition
import CliquePowers.EntropyMixture

namespace CliquePowers.Entropy
open Finset Real
noncomputable section
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The Bernoulli comparison in Lemma 8. Given the earlier coordinates,
the two possible next coordinates have the same marginal law and are distinct. -/
theorem decrement (P : Law α) (T : α → β) (X Y : α → γ)
    (same : push P (fun a => (T a,X a)) = push P (fun a => (T a,Y a)))
    (distinct : ∀ a, 0 < P.mass a → X a ≠ Y a) :
    exp (given P Y (fun a => (T a,X a))) + 1 ≤ exp (given P X T) := by
  classical
  let M := push P (fun a => (T a,X a))
  let B := push P T
  let diagonal := fun a => ((T a,X a),X a)
  let actual := fun a => ((T a,X a),Y a)
  let D := push P diagonal
  let J := push P actual
  have disjoint (v) : D.mass v=0 ∨ J.mass v=0 := by
    by_cases e : v.1.2=v.2
    · right
      apply le_antisymm _ (J.nonneg v)
      apply le_of_not_gt
      intro pos
      obtain ⟨a,h,ha⟩ := (push_mass_pos_iff P actual v).mp pos
      subst v; exact distinct a ha e
    · left
      apply le_antisymm _ (D.nonneg v)
      apply le_of_not_gt
      intro pos
      obtain ⟨a,rfl,_⟩ := (push_mass_pos_iff P diagonal v).mp pos
      exact e rfl
  obtain ⟨p,q,hp,hq,one,volume⟩ := optimized_mixture D J disjoint
  let N := mix D J p q hp hq one
  let t (v : (β×γ)×γ) := v.1.1
  let x (v : (β×γ)×γ) := v.1.2
  let y (v : (β×γ)×γ) := v.2
  have left : push N (fun v => (t v,x v)) = M := by
    simp only [N,push_mix,D,J,push_comp]
    exact mix_self M _ _ _ _ _
  have right : push N (fun v => (t v,y v)) = M := by
    simp only [N,push_mix,D,J,push_comp]
    change mix M (push P (fun a => (T a,Y a))) p q hp hq one=M
    rw [←same]; exact mix_self M _ _ _ _ _
  have marginal : push N t = B := by
    simp only [N,push_mix,D,J,push_comp]
    exact mix_self B _ _ _ _ _
  have entropyD : nats D = nats M := by
    let diag (v : β×γ) := (v,v.2)
    have eq : push M diag=D := push_comp P _ _
    rw [←eq,nats_push_inj M diag (fun _ _ h => congrArg Prod.fst h)]
  have cap := conditional_pair N t x y (left.trans right.symm)
  have total : nats (push N (fun a => ((t a,x a),y a))) = nats N :=
    nats_push_inj N _ (fun _ _ h => h)
  rw [total,left,marginal] at cap
  change nats N = _ at volume
  rw [volume,entropyD] at cap
  have bound := exp_le_exp.mpr cap
  rw [exp_log (add_pos (exp_pos _) (exp_pos _))] at bound
  change exp (nats J - nats M) + 1 ≤ exp (nats M-nats B)
  calc
    _ = (exp (nats J)+exp (nats M))/exp (nats M) := by rw [exp_sub]; field_simp
    _ ≤ exp (2*nats M-nats B)/exp (nats M) :=
      div_le_div_of_nonneg_right (by simpa only [add_comm] using bound) (exp_pos _).le
    _ = _ := by rw [←exp_sub]; congr 1; ring

omit [Fintype β] in
theorem observed_eq_iff {n : ℕ} (u v : Fin n → β) (k : ℕ) :
    observed u k = observed v k ↔ ∀ i, i.val < k → u i=v i := by
  constructor
  · intro h i lt
    simpa only [observed,if_pos lt,Option.some.injEq] using congrFun h i
  · intro h
    funext i
    by_cases hi : i.val < k <;> simp [observed,hi,h]

theorem nats_fibers (P : Law α) (X : α → β) (Y : α → γ)
    (same : ∀ a b, X a = X b ↔ Y a = Y b) : nats (push P X)=nats (push P Y) := by
  classical
  simp only [nats_push,push_mass,same]

theorem step_decrement {n : ℕ} (P : Law α) (X : α → Fin n → β) (i j : Fin n)
    (adj : j.val=i.val+1)
    (same : push P (fun a => (observed (X a) i.val,X a i)) =
      push P (fun a => (observed (X a) i.val,X a j)))
    (distinct : ∀ a, 0<P.mass a → X a i≠X a j) :
    exp (stepH P X j)+1 ≤ exp (stepH P X i) := by
  let T := fun a => observed (X a) i.val
  let U := fun a => observed (X a) j.val
  let V := fun a => (T a,X a i)
  have fibers (a b : α) : V a=V b ↔ U a=U b := by
    simp only [V,T,U,Prod.mk.injEq,observed_eq_iff,adj]
    constructor
    · rintro ⟨prev,here⟩ l lt
      by_cases eq : l=i
      · simpa [eq] using here
      · exact prev l (by have := Fin.ext_iff.not.mp eq; omega)
    · intro h
      exact ⟨fun l lt => h l (by omega),h i (by omega)⟩
  have head := nats_fibers P V U fibers
  have joint := nats_fibers P (fun a => (V a,X a j)) (fun a => (U a,X a j))
    (fun a b => by simp only [Prod.mk.injEq,fibers])
  have eq : given P (fun a => X a j) V = stepH P X j := by
    unfold given stepH
    rw [joint,head]
    rfl
  exact eq ▸ decrement P T (fun a => X a i) (fun a => X a j) same distinct

end
end CliquePowers.Entropy
