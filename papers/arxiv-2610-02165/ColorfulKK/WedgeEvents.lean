import ColorfulKK.PlaneMixture
import ColorfulKK.PlaneTriangles

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {U W I : Type*} [Fintype U] [Fintype W] [Fintype I]

def prob (P : Law U) (E : U → Prop) : ℝ := eventMass P (univ.filter E)

theorem prob_eq_sum (P : Law U) (E : U → Prop) :
    prob P E = ∑ u, if E u then P.mass u else 0 := by rw [prob,eventMass,sum_filter]

theorem prob_nonneg (P : Law U) (E : U → Prop) : 0 ≤ prob P E :=
  sum_nonneg (fun x _ => P.nonneg x)

theorem prob_union_bound (P : Law U) (A B C D : U → Prop) (cover : ∀ u, A u ∨ B u ∨ C u ∨ D u) :
    1 ≤ prob P A + prob P B + prob P C + prob P D := by
  simp only [prob_eq_sum,←sum_add_distrib,←P.total]
  apply sum_le_sum
  intro x _
  have h := cover x
  have p := P.nonneg x
  split_ifs <;> first | positivity | linarith | tauto

theorem prob_push (P : Law U) (f : U → W) (E : W → Prop) : prob (push P f) E = prob P (E ∘ f) := by
  have h := push_expect P f (fun w => if E w then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [prob_eq_sum,prob_eq_sum,h]
  apply sum_congr rfl
  intro u _
  by_cases e : E (f u) <;> simp [e]

theorem prob_mixture (P : Law I) (A : I → Law U) (E : U → Prop) :
    prob (mixture P A) E = ∑ i, P.mass i * prob (A i) E := by
  simp only [prob,eventMass,mixture_mass,mul_sum]
  rw [sum_comm]

theorem prob_component (P : Law I) (A : I → Law U) (E : U → Prop) (i : I) :
    P.mass i * prob (A i) E ≤ prob (mixture P A) E := by
  rw [prob_mixture]
  exact single_le_sum (fun t _ => mul_nonneg (P.nonneg t) (prob_nonneg _ _)) (mem_univ i)

theorem iid3_pairs (P Q R : Law U) :
    push (iid3 P Q R) Prod.fst = iid2 P Q ∧
    push (iid3 P Q R) (fun z => (z.1.1,z.2)) = iid2 P R ∧
    push (iid3 P Q R) (fun z => (z.1.2,z.2)) = iid2 Q R := by
  refine ⟨joint_fst ..,?_,?_⟩
  · have h := joint_observe (iid2 P Q) Prod.fst (fun _ => R)
    simpa only [iid3,iid2,joint_fst,Function.comp_def] using h
  · have h := joint_observe (iid2 P Q) Prod.snd (fun _ => R)
    have snd : push (iid2 P Q) Prod.snd = Q := by
      apply Law.ext_mass
      intro x
      change (mixture P (fun _=>Q)).mass x=Q.mass x
      simp [mixture_mass,←sum_mul,P.total]
    rw [snd] at h
    simpa only [iid3,iid2,Function.comp_def] using h

variable {r : ℕ} (G : Graph U r) (H : Graph I r) (A : I → Law U)

def badTriple (z : (U × U) × U) := ¬ G.Rainbow z.1.1 z.1.2 z.2

omit [Fintype I] in
theorem bad_component {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (bad : ¬ H.Rainbow i j k) :
    1 ≤ prob (iid3 (A i) (A j) (A k)) (badTriple G) +
      wrongColor G H A i j + wrongColor G H A i k + wrongColor G H A j k := by
  let Q := iid3 (A i) (A j) (A k)
  let E (i j : I) := fun p : U × U => G.color p.1 p.2 ≠ H.color i j
  obtain ⟨e1,e2,e3⟩ := iid3_pairs (A i) (A j) (A k)
  have h := prob_union_bound Q (badTriple G) (E i j ∘ Prod.fst)
    (E i k ∘ (fun z => (z.1.1,z.2))) (E j k ∘ (fun z => (z.1.2,z.2))) (by
      rintro ⟨⟨x,y⟩,z⟩
      by_contra! hn
      obtain ⟨rb,e,f,g⟩ := hn
      have realTri : G.Rainbow x y z := Classical.byContradiction rb
      have a : G.color x y = H.color i j := Classical.byContradiction e
      have b : G.color x z = H.color i k := Classical.byContradiction f
      have c : G.color y z = H.color j k := Classical.byContradiction g
      obtain ⟨_,_,_,p,q,s,l,m,n⟩ := realTri
      exact bad ⟨ij,ik,jk,a ▸ p,b ▸ q,c ▸ s,a ▸ b ▸ l,a ▸ c ▸ m,b ▸ c ▸ n⟩)
  rw [←prob_push,←prob_push,←prob_push] at h
  simpa only [Q,e1,e2,e3,prob,E,wrongColor] using h

def triangleLaw [DecidableEq U] (P : Law (G.Sample 3)) :=
  push P (fun a => (G.pair 0 1 a,G.vertex 2 a))

theorem prob_bad_zero [DecidableEq U] (P : Law (G.Sample 3)) :
    prob (triangleLaw G P) (badTriple G) = 0 := by
  rw [triangleLaw,prob_push,prob_eq_sum]
  apply sum_eq_zero
  intro a _
  have h := (G.rainbowEquiv a).prop
  exact if_neg (by exact fun bad => bad h)

end
end ColorfulKK.Stability
