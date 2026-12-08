import VertexMinor.RowTail

namespace VertexMinor.FreshEdges
open Finset Real SimpleGraph EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

private theorem product_fibers (P : Law I) (Q : Law J) (E : I×J→Prop) :
    prob (independentPair P Q) E=∑x,P.mass x*prob Q (fun y=>E (x,y)) := by
  simp only [prob,independentPair,Fintype.sum_prod_type,mul_sum,mul_ite,mul_zero]

private theorem product_failure (P : Law I) (Q : Law J) (s t : I→Prop) (bad : I×J→Prop)
    {ε : ℝ} (positive : 0≤ε)
    (per : ∀x, ¬s x → ¬t x → prob Q (fun y=>bad (x,y))≤ε) :
    prob (independentPair P Q) bad ≤ prob P s+prob P t+ε := by
  rw [product_fibers]
  calc
    _ ≤ ∑x,P.mass x*((if s x then 1 else 0)+(if t x then 1 else 0)+ε) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
      have cap := prob_le_one Q (fun y=>bad (x,y))
      by_cases hs : s x <;> by_cases ht : t x <;> simp [hs,ht] <;> first | exact per x hs ht | linarith
    _ = _ := by simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul,prob_indicator]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A fixed pair of roots admits a clean two-vertex extension except with the
sum of the two row lower tails and the empty-bipartite-cut probability. -/
theorem fixed_pair (F : Finset V) (u v : F) (uv : u≠v) {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    let μ := ((Fᶜ : Finset V).card:ℝ)*p*(1-p)^(F.card-1)
    prob (graphLaw V p hp hq) (fun G=>¬∃a b, ExtendsPath G F (u.val,v.val) a b) ≤
      2*exp (-μ/8)+exp (-p*μ^2/4) := by
  let P := iidBits p hp hq (↥Fᶜ×↥F)
  let Q := iidBits p hp hq (Pair (↥Fᶜ))
  let row := iidBits p hp hq (↥F)
  let μ := ((Fᶜ : Finset V).card:ℝ)*p*(1-p)^(F.card-1)
  let A (w : F) (X : ↥Fᶜ×↥F→Bit) := hits (Function.curry X) (singletonRow w)
  let low (w : F) (X : ↥Fᶜ×↥F→Bit) := ((A w X).card:ℝ)<μ/2
  let empty (z : (↥Fᶜ×↥F→Bit)×(Pair (↥Fᶜ)→Bit)) :=
    ¬∃ a∈A u z.1, ∃ b∈A v z.1, (decode z.2).Adj a b
  have tails (w : F) : prob P (low w)≤exp (-μ/8) := by
    let E (x : ↥Fᶜ→↥F→Bit) := ((hits x (singletonRow w)).card:ℝ)<μ/2
    change prob P (fun x=>E (Function.curry x))≤_
    rw [←prob_after_push,show push P Function.curry=_ from rows_law hp hq]
    have h := half_tail (I:=↥Fᶜ) row (singletonRow w)
    simpa only [row,E,singletonRow_mass,Fintype.card_coe,μ,mul_assoc] using h
  have ext (G : SimpleGraph V) : (¬∃a b, ExtendsPath G F (u.val,v.val) a b) → empty (extract F G) := by
    intro fail witness
    obtain ⟨a,ha,b,hb,ab⟩ := witness
    have adj (w : F) (c : ↥Fᶜ) (hc : c∈A w (extract F G).1) (x : V) (hx : x∈F) :
        G.Adj c.val x ↔ x=w.val := by
      have r := mem_hits.mp hc
      have cell := congrFun r (⟨x,hx⟩ : F)
      rw [←first_adj F G c ⟨x,hx⟩]
      change (extract F G).1 (c,⟨x,hx⟩)=_ at cell
      rw [cell]
      simp [singletonRow,Subtype.ext_iff]
    have d := ab.ne
    have bit : (extract F G).2 (pair a b d)=1 := (decode_edge _ (pair a b d)).mp ab
    exact fail ⟨a.val,b.val,⟨mem_compl.mp a.prop,mem_compl.mp b.prop,
      (second_adj F G a b d).mp bit,adj _ _ ha,adj _ _ hb⟩⟩
  have noCross (X : ↥Fᶜ×↥F→Bit) (hu : ¬low u X) (hv : ¬low v X) :
      prob Q (fun Y=>empty (X,Y))≤exp (-p*μ^2/4) := by
    have dis : Disjoint (A u X) (A v X) := by
      rw [Finset.disjoint_left]
      intro a h₁ h₂
      have eq := (mem_hits.mp h₁).symm.trans (mem_hits.mp h₂)
      have h := congrFun eq u
      simp [singletonRow,uv] at h
    let C := cross dis
    have sub (Y : Pair (↥Fᶜ)→Bit) (h : empty (X,Y)) : ∀e : A u X × A v X,Y (C e)≠1 := by
      rintro ⟨a,b⟩ eq
      exact h ⟨a.val,a.prop,b.val,b.prop,(decode_edge Y (C (a,b))).mpr eq⟩
    have bound := (prob_mono Q _ _ sub).trans_eq (none_selected hp hq C)
    simp only [Fintype.card_prod,Fintype.card_coe] at bound
    have base : 1-p≤exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have sizes := mul_le_mul (le_of_not_gt hu) (le_of_not_gt hv)
      (show 0≤μ/2 by dsimp [μ]; positivity) (by positivity)
    calc
      _ ≤ _ := bound
      _ ≤ (exp (-p))^((A u X).card*(A v X).card) := pow_le_pow_left₀ (sub_nonneg.mpr hq) base _
      _ ≤ _ := by
        rw [←exp_nat_mul,exp_le_exp]
        push_cast
        nlinarith [mul_nonneg hp (sub_nonneg.mpr sizes)]
  have exposure := (prob_mono (graphLaw V p hp hq) _ _ ext).trans_eq (prob_after_push _ _ empty).symm
  rw [extract_law] at exposure
  have fail := product_failure P Q (low u) (low v) empty (exp_pos _).le noCross
  exact exposure.trans (fail.trans (by linarith [tails u,tails v]))

end
end VertexMinor.FreshEdges
