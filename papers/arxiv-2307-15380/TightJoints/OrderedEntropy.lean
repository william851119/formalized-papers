import TightJoints.OrderedEdges

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section

/-- The uniform-law entropy bound used for the ordered tuples. -/
private theorem entropy_test {A : Type*} [Fintype A] [Nonempty A] (z : A→ℝ)
    (pos : ∀ a,0<z a) (total : ∑ a,z a≤1) :
    (Fintype.card A:ℝ)*log (Fintype.card A:ℝ)+(∑ a,log (z a))≤0 := by
  let n := (Fintype.card A:ℝ)
  have h : 0<n := Nat.cast_pos.mpr Fintype.card_pos
  have point (a : A) : log n+log (z a) ≤ n*z a-1 := by
    rw [←log_mul h.ne' (pos a).ne']
    exact log_le_sub_one_of_pos (mul_pos h (pos a))
  have bound := sum_le_sum (s:=univ) fun a _ => point a
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←mul_sum] at bound
  have norm := mul_le_mul_of_nonneg_left total h.le
  dsimp [n] at bound norm
  linarith

variable {V I : Type*} [Fintype V] [Fintype I] (G : Finset (Finset V)) [Nonempty G]
variable (kind : V → I) (m : I → ℕ)

/-- Sum the logarithmic entropy bound over the uniformly ordered edges.
Each edge has exactly the product of the class factorials orderings. -/
theorem ordered_entropy (uniform : ∀ e i,(block G kind e i).card=m i)
    (q : V→ℝ) (nonneg : ∀ v,0≤q v) (seen : ∀ e : G,∀ v∈e.val,0<q v)
    (norm : ∀ i,(∑ v∈univ.filter (fun v => kind v=i),q v)=1) :
    (G.card:ℝ)*log ((G.card:ℝ)*∏ i,((m i).factorial:ℝ))+
      (∑ e : G, ∑ v∈e.val,log (q v))≤0 := by
  classical
  let J := Slots m
  let W := OrderedEdge G kind m
  let z (y : J→V) := ∏ j,if kind (y j)=j.1 then q (y j) else 0
  have nz (w : W) : 0< z (word G kind m w) := by
    apply prod_pos
    intro j _
    rw [if_pos (word_kind G kind m w j)]
    exact seen w.1 _ (mem_filter.mp (w.2 j.1 j.2).property).1
  have nth (j : J) : (∑ v,if kind v=j.1 then q v else 0)=1 := by
    rw [←sum_filter]
    exact norm _
  have all : ∑ y,z y=1 := by
    unfold z
    rw [←Fintype.prod_sum (fun (j : J) (v : V) => if kind v=j.1 then q v else 0)]
    simp only [nth,prod_const_one]
  have selected : ∑ w : W,z (word G kind m w) ≤ 1 := by
    rw [←all,←sum_image (s:=univ) (g:=word G kind m) (f:=z)
      (fun _ _ _ _ h => word_injective G kind m h)]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro y _ _
    exact prod_nonneg fun j _ => by split <;> simp [nonneg]
  let t := ∏ i,(m i).factorial
  have tpos : 0<t := prod_pos fun i _ => Nat.factorial_pos _
  have wc : Fintype.card W=G.card*t := ordered_count G kind m uniform
  have gc : 0<G.card := (Fintype.card_coe G) ▸ Fintype.card_pos
  letI : Nonempty W := Fintype.card_pos_iff.mp (wc ▸ Nat.mul_pos gc tpos)
  have point (w : W) : log (z (word G kind m w))=∑ v∈w.1.val,log (q v) := by
    unfold z
    simp only [word_kind,if_true]
    rw [log_prod fun j _ => (seen w.1 _ (mem_filter.mp (w.2 j.1 j.2).property).1).ne']
    exact sum_word G kind m w (fun v => log (q v))
  have group : (∑ w : W,log (z (word G kind m w))) = (t:ℝ)*(∑ e : G,∑ v∈e.val,log (q v)) := by
    simp only [point,W,OrderedEdge,Fintype.sum_sigma,sum_const,card_univ,nsmul_eq_mul,
      order_count G kind m uniform,←mul_sum,t]
  have b := entropy_test (fun w : W => z (word G kind m w)) nz selected
  rw [wc,Nat.cast_mul,group] at b
  have pos : (0:ℝ)<t := Nat.cast_pos.mpr tpos
  have f : (G.card:ℝ)*log ((G.card:ℝ)*t) + (∑ e : G,∑ v∈e.val,log (q v)) ≤ 0 :=
    nonpos_of_mul_nonpos_left (by
      rw [add_mul]
      convert b using 1
      ring : _ * (t:ℝ) ≤ 0) pos
  simpa only [t,Nat.cast_prod] using f

end
end TightJoints.Multiplicity
