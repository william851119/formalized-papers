import BrownErdosSos.ColorMoment
import BrownErdosSos.QuarterTail
import BrownErdosSos.BlueAverage

namespace BrownErdosSos.Packing
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r t : ℕ}

/-- A positive lower coefficient for the mean degree of the auxiliary hypergraph. -/
def degreeCoefficient (S : Seed V r t) (p : ℝ) : ℝ :=
  ((S.J.card*t.factorial:ℕ):ℝ)*patternProbability S p/2^(Fintype.card V-t)

theorem coefficient_pos (S : Seed V r t) (fit : t≤r) {p : ℝ} (hp : 0<p) (hq : p<1) :
    0<degreeCoefficient S p := by
  have reserved := card_pos.mpr (has_reserved S fit)
  have pos := Nat.factorial_pos t
  unfold degreeCoefficient patternProbability
  positivity

theorem degree_lower (S : Seed V r t) {n : ℕ} (tr : t≤r) (large : 2*Fintype.card V≤n)
    {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    degreeCoefficient S p*(n:ℝ)^(Fintype.card V-t)≤expectedDegree S n p := by
  obtain ⟨e,he⟩ := S.nonemptyE
  have tm : t≤Fintype.card V := tr.trans ((S.uniformE e he) ▸ e.card_le_univ)
  have low := desc_lower tm large
  have pos : 0≤((S.J.card*t.factorial:ℕ):ℝ)*patternProbability S p :=
    mul_nonneg (Nat.cast_nonneg _) (patternProbability_mem S hp hq).1
  have all := mul_le_mul_of_nonneg_left low pos
  calc _ = ((S.J.card*t.factorial:ℕ):ℝ)*patternProbability S p*((n:ℝ)/2)^(Fintype.card V-t) := by
             unfold degreeCoefficient
             rw [div_pow]
             ring
       _ ≤ _ := all
       _ = _ := by simp only [expectedDegree,Nat.cast_mul]; ring

def degreeBad (S : Seed V r t) (p : ℝ) (n : ℕ) (c : Finset (Fin n)→Bit) : Prop :=
  ∃ x : (univ : Finset (Fin n)).powersetCard t,
    expectedDegree S n p/quarterRoot n≤|countAtRoot S x.val c-expectedDegree S n p|

/-- Union bound over all t-sets. The even moment order is 4(t+1), which
leaves a factor n⁻¹ after summing over the possible roots. -/
theorem degreeBad_bound (S : Seed V r t) (tr : t<r) {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∃K : ℝ,0<K ∧ ∃N : ℕ,∀n≥N,
      prob (iidBits p hp.le hq.le _) (degreeBad S p n)≤K/n := by
  classical
  let m := Fintype.card V
  let b := m-t
  let a := t+1
  let k := 4*a*b-2*a
  let C := (t+k)^(m*(4*a))
  let c := degreeCoefficient S p
  let K := (C:ℝ)/c^(4*a)
  have cpos : 0<c := coefficient_pos S tr.le hp hq
  obtain ⟨e,he⟩ := S.nonemptyE
  have rm : r≤m := (S.uniformE e he) ▸ e.card_le_univ
  have bpos : 0<b := Nat.sub_pos_of_lt (tr.trans_le rm)
  have kpos : 0<k := by
    have h := Nat.mul_le_mul_left (4*a) bpos
    dsimp only [k,a] at *
    omega
  have Cpos : 0<C := pow_pos (by omega : 0<t+k) _
  refine ⟨K,div_pos (by exact_mod_cast Cpos) (pow_pos cpos _),max (2*m) k,?_⟩
  intro n large
  have kn : k≤n := (le_max_right ..).trans large
  have mn : 2*m≤n := (le_max_left ..).trans large
  have hn := kpos.trans_le kn
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  let P := iidBits p hp.le hq.le (Finset (Fin n))
  let D := expectedDegree S n p
  let L := D/quarterRoot n
  let B (x : Finset (Fin n)) (out : Finset (Fin n)→Bit) := L≤|countAtRoot S x out-D|
  let U := (univ : Finset (Fin n)).powersetCard t
  have low : c*(n:ℝ)^b≤D := degree_lower S tr.le mn hp.le hq.le
  have dpos : 0<D := (mul_pos cpos (pow_pos nn _)).trans_le low
  have lpos : 0<L := div_pos dpos (quarterRoot_pos hn)
  have rate (x : U) : prob P (B x.val)≤K/(n:ℝ)^a := by
    have even : 2*(2*a)=4*a := by omega
    have tail := rooted_tail_bound S x.val (mem_powersetCard.mp x.prop).2 p hp.le hq.le
      (2*a) k (by rw [even]) kn L lpos
    apply quarter_tail hn bpos (k:=k) (a:=a) rfl cpos (prob_nonneg ..) low
    rw [mul_comm (C:ℝ)]
    simpa only [even,C,m,Nat.cast_mul,Nat.cast_pow] using tail
  change prob P (fun out=>∃x : U,B x.val out)≤_
  apply (prob_union_le P (fun (x : U) out=>B x.val out)).trans
  have sum := sum_le_sum (s:=univ) fun (x : U) _=>rate x
  apply sum.trans
  simp only [sum_const,card_univ,Fintype.card_coe,U,card_powersetCard,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have count : (n.choose t:ℝ)≤(n:ℝ)^t := by exact_mod_cast Nat.choose_le_pow n t
  apply (mul_le_mul_of_nonneg_right count (by dsimp [K]; positivity)).trans
  dsimp only [a]
  rw [pow_succ]
  apply le_of_eq
  field_simp

/-- The blue resource set and simultaneous degree estimates in the packing argument. -/
theorem blue_regular (S : Seed V r t) (tr : t<r) (ε : ℝ) (pos : 0<ε) (small : ε<1) :
    ∃N : ℕ,∀n≥N,∃blue : Graph (Fin n),
      blue⊆univ.powersetCard t ∧ (1-ε)*(n.choose t:ℝ)≤blue.card ∧
      ∀x∈blue, |(((roots S x).filter (Admissible S blue)).card:ℝ)-expectedDegree S n (1-ε/2)|≤
        expectedDegree S n (1-ε/2)/quarterRoot n := by
  let p := 1-ε/2
  have hp : 0<p := by dsimp [p]; linarith
  have hq : p<1 := by dsimp [p]; linarith
  obtain ⟨K,_,N,tail⟩ := degreeBad_bound S tr hp hq
  obtain ⟨M,gt⟩ := exists_nat_gt (K/(ε/2))
  refine ⟨max (max N M) (t+1),?_⟩
  intro n large
  have nN : N≤n := ((le_max_left N M).trans (le_max_left ..)).trans large
  have nM : M≤n := ((le_max_right N M).trans (le_max_left ..)).trans large
  have nt : t+1≤n := (le_max_right ..).trans large
  have nn : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have rare : prob (iidBits p hp.le hq.le _) (degreeBad S p n)<ε/2 := by
    apply (tail n nN).trans_lt
    apply (div_lt_iff₀ nn).mpr
    have cast : (M:ℝ)≤n := by exact_mod_cast nM
    have h := (div_lt_iff₀ (by linarith : 0<ε/2)).mp (gt.trans_le cast)
    linarith
  obtain ⟨c,good,many⟩ := choose_coloring (W:=Fin n) t p (ε/2) hp.le hq.le
    (by dsimp [p]; linarith) (by simpa using (by omega : t≤n)) _ rare
  refine ⟨colorFamily t c,filter_subset ..,?_,?_⟩
  · simpa only [p,show 1-ε/2-ε/2=1-ε by ring,Fintype.card_fin] using many
  · intro x hx
    obtain ⟨xt,blue⟩ := mem_filter.mp hx
    have bound := lt_of_not_ge (fun fail=>good ⟨⟨x,xt⟩,fail⟩)
    simpa only [countAtRoot_blue S x c blue] using bound.le

end
end BrownErdosSos.Packing
