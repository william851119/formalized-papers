import ConvexHoles.EscapeCount
import ConvexHoles.GenusLocal
import ConvexHoles.TowerGenusArithmetic

namespace ConvexHoles.Tower.PlaceModel
open Finset Module WithZero
open scoped Classical WithZero
noncomputable section
variable {P : ℕ → Type*} {T : QuadraticPlaceTree P} (M : PlaceModel T)

/-- The distinguished simple pole remains rational through all the
quadratic extensions, by total ramification and the fundamental identity. -/
theorem infinity_degree (initial : T.degree 0 (M.infinity 0)=1) (n : ℕ) :
    T.degree n (M.infinity n)=1 := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    have unique : T.fiber n (M.infinity n)={M.infinity (n+1)} := by
      ext a
      rw [T.mem_fiber,M.infinity_children,mem_singleton]
    have total := T.fundamental n (M.infinity n)
    rw [unique,sum_singleton] at total
    have ram := (M.simple_above (M.infinity (n+1)) (by rw [M.infinityParent,M.infinityVal,(level n).simple])).1
    rw [ram] at total
    rw [T.degree_above n (M.infinity n) _ ((T.mem_fiber ..).mpr (M.infinityParent n)),ih,one_mul]
    omega

/-- Apply the Riemann–Roch formula of two successive fields to the
actual coefficient of their Artin–Schreier root. The place counting and
classification of poles are established by the local model. -/
theorem tower_genus_step (n g g' : ℕ) (initial : T.degree 0 (M.infinity 0)=1)
    [∀D,FiniteDimensional BitField (divisorSpace (M.v n) D)]
    [∀D,FiniteDimensional BitField (divisorSpace (M.v (n+1)) D)]
    (rr : ∀ D,2*(g:ℤ)-1≤divisorDegree (T.degree n) D →
      (finrank BitField (divisorSpace (M.v n) D):ℤ)=divisorDegree (T.degree n) D+1-g)
    (rr' : ∀ D,2*(g':ℤ)-1≤divisorDegree (T.degree (n+1)) D →
      (finrank BitField (divisorSpace (M.v (n+1)) D):ℤ)=divisorDegree (T.degree (n+1)) D+1-g')
    (finitePoles : ∀f : (level n).carrier, ∃ D : P n →₀ ℤ,0≤D ∧ f∈divisorSpace (M.v n) D) :
    g'+1≤2*g+2*2^((n+1)/2) := by
  obtain ⟨S,away,mass,simple,shift⟩ := M.simple_pole_partition n
  obtain ⟨C,dis,notc,⟨localBounds⟩⟩ := local_bounds_of_pole_classification (M.v n) (M.v (n+1))
    (level n).nextBase (level n).x (level n).nextRoot (level n).next_equation
    (T.parent n) (T.ramification n) (fun q => ⟨(M.positive n q).1,(M.positive n q).2.1⟩)
    (M.restrict n) (M.infinity n) (M.infinity (n+1)) (M.infinity_children n)
    S simple shift (finitePoles (level n).x)
  have genus := quadratic_genus_upper (M.v n) (M.v (n+1)) (T.degree n) (T.degree (n+1)) g g'
    rr rr' finitePoles (level n).nextBase (level n).nextRoot (rootCoefficient (level n).x)
    (rootCoefficient_pair (level n).x) (T.parent n) (M.infinity n) (M.infinity (n+1))
    (M.infinity_degree initial n) (M.infinity_degree initial (n+1)) S C dis away notc localBounds
  rw [mass] at genus
  have pos : 0<(2:ℕ)^((n+1)/2) := pow_pos (by decide) _
  omega

/-- The one-sided genus bound sufficient for the Xing–Niederreiter
binary sequence, with the exact square-root saving at every level. -/
theorem genus_at_sequence_level (g : ℕ → ℕ) (base : g 0=0) (initial : T.degree 0 (M.infinity 0)=1)
    [∀n D,FiniteDimensional BitField (divisorSpace (M.v n) D)]
    (rr : ∀n D,2*(g n:ℤ)-1≤divisorDegree (T.degree n) D →
      (finrank BitField (divisorSpace (M.v n) D):ℤ)=divisorDegree (T.degree n) D+1-g n)
    (finitePoles : ∀n (f : (level n).carrier), ∃ D : P n →₀ ℤ,0≤D ∧ f∈divisorSpace (M.v n) D)
    (k : ℕ) : (g (k+1):ℝ)≤6*2^k-4*Real.sqrt (2*(2:ℝ)^k)+1 :=
  binary_genus_bound_of_le g base (fun n => M.tower_genus_step n (g n) (g (n+1)) initial
    (rr n) (rr (n+1)) (finitePoles n)) k

end
end ConvexHoles.Tower.PlaceModel
