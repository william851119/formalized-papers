import ConvexHoles.GenusStep
import ConvexHoles.TowerOrders

namespace ConvexHoles
open Finset Module WithZero
open scoped WithZero CharTwo
noncomputable section

variable {K L P P' : Type*} [Field K] [Field L] [CharP L 2]
  [Algebra BitField K] [Algebra BitField L]

/-- At each simple pole, parity forces index two and the defining
root z has pole order three in the extension. -/
theorem lifted_simple_pole (E : K →+* L) {x : K} {z : L} (step : TowerStep (E x) z)
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) (e : ℕ) (pos : 0<e) (bound : e≤2)
    (restrict : ∀ a,w (E a)=(v a)^e) (simple : v x=exp (1:ℤ)) :
    e=2 ∧ w z=exp (3:ℤ) := by
  have ord : w (E x)=exp (e:ℤ) := by rw [restrict,simple,←exp_nsmul]; simp
  obtain ⟨two,next,_⟩ := tower_simple_pole w step pos bound ord
  subst e
  have nx : E x≠0 := by intro h; rw [h,map_zero] at ord; exact exp_ne_zero ord.symm
  have wz : w z=w (z/E x)*w (E x) := by rw [←map_mul,div_mul_cancel₀ _ nx]
  rw [wz,next,ord,←exp_add]
  exact ⟨rfl,rfl⟩

/-- Construct all local estimates needed in the dimension proof from
the simple poles and removable Artin–Schreier principal parts on the
base field. Finiteness of the exceptional set follows from the polar
divisor of x. -/
theorem local_bounds_of_pole_classification
    (v : P → Valuation K ℤᵐ⁰) (w : P' → Valuation L ℤᵐ⁰)
    (E : K →+* L) (x : K) (z : L) (step : TowerStep (E x) z)
    (parent : P' → P) (e : P' → ℕ) (range : ∀ q,0<e q ∧ e q≤2)
    (restrict : ∀ q a,w q (E a)=(v (parent q) a)^(e q))
    (Q : P) (Q' : P') (unique : ∀ q,parent q=Q ↔ q=Q')
    (S : Finset P) (simple : ∀ p,p=Q ∨ p∈S → v p x=exp (1:ℤ))
    (removable : ∀ p,p≠Q → p∉S → 1<v p x → ∃ c : K,v p (x^3-(c^2+c))≤1)
    (finitePoles : ∃ D : P →₀ ℤ,0≤D ∧ x∈divisorSpace v D) :
    ∃ C : Finset P,Disjoint S C ∧ Q∉C ∧ Nonempty (StepLocalBounds E z v w parent Q Q' S C) := by
  classical
  obtain ⟨D,_,cover⟩ := finitePoles
  let C := D.support.filter fun p => p≠Q ∧ p∉S ∧ 1<v p x
  have cell (p : P) : p∈C ↔ p≠Q ∧ p∉S ∧ 1<v p x := by
    dsimp [C]
    rw [mem_filter]
    constructor
    · exact And.right
    · intro H
      refine ⟨Finsupp.mem_support_iff.mpr ?_,H⟩
      intro zero
      have h := cover p
      rw [zero,exp_zero] at h
      exact H.2.2.not_ge h
  have choose (p : P) (hp : p∈C) := removable p ((cell p).mp hp).1 ((cell p).mp hp).2.1 ((cell p).mp hp).2.2
  let shift (p : P) := if hp : p∈C then (choose p hp).choose else 0
  have atSimple (q : P') (hp : parent q=Q ∨ parent q∈S) :=
    lifted_simple_pole E step (v (parent q)) (w q) (e q) (range q).1 (range q).2 (restrict q) (simple _ hp)
  have atQ := atSimple Q' (Or.inl ((unique Q').mpr rfl))
  refine ⟨C,Finset.disjoint_left.mpr (fun {p} hS hC => ((cell p).mp hC).2.1 hS),
    fun h => ((cell _).mp h).1 rfl,⟨⟨e,restrict,unique,atQ.1,atQ.2.le,
    fun q h => (atSimple q (Or.inr h)).1, fun q h => (atSimple q (Or.inr h)).2.le,shift,?_,?_⟩⟩⟩
  · intro q hC
    let c := shift (parent q)
    have hc : v (parent q) (x^3-(c^2+c))≤1 := by
      simpa only [c,shift,dif_pos hC] using (choose (parent q) hC).choose_spec
    apply artin_root_regular (w q)
    change w q ((z-E c)^2+(z-E c))≤1
    have id : (z-E c)^2+(z-E c)=E (x^3-(c^2+c)) := by
      rw [map_sub,map_add,map_pow,map_pow,←step,CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.add_sq]
      ring
    rw [id,restrict]
    exact pow_le_one₀ zero_le' hc
  · intro q nq ns nc
    have small : v (parent q) x≤1 := le_of_not_gt (fun h => nc ((cell _).mpr ⟨nq,ns,h⟩))
    apply artin_root_regular (w q)
    rw [step,map_pow,restrict]
    exact pow_le_one₀ zero_le' (pow_le_one₀ zero_le' small)

end
end ConvexHoles
