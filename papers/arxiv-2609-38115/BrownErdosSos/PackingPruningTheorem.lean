import BrownErdosSos.PackingRetained
import BrownErdosSos.PackingThinScalePlentiful

namespace BrownErdosSos.Packing
open Finset Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {V : Type*} [Fintype V] {r t k : ℕ}

/-- Sparse independent thinning followed by trimming excess resources, heavy
conflict degrees and the candidate supports of all short incidence cycles. -/
theorem pruned_supply (S : Seed V r t) (ht : 2≤t) (fit : t<r) (hk : 2≤k)
    (strict : StrictFree S.E (r-t) t k) (girth : GirthAbove S (k/2))
    (δ : ℝ) (pos : 0<δ) (lt : δ<1) : PrunedSupply S k δ := by
  classical
  let η := δ/8
  have ep : 0<η := div_pos pos (by norm_num)
  have es : η≤1/8 := by dsimp [η]; linarith
  have diff : 7*η≤δ := by dsimp [η]; linarith
  let m := Fintype.card V
  let a := m-t
  have rm : r≤m := by obtain ⟨e,he⟩ := S.nonemptyE; exact (S.uniformE e he) ▸ e.card_le_univ
  have ap : 0<a := Nat.sub_pos_of_lt (fit.trans_le rm)
  let p := 1-η/2
  have pp : 0<p := by dsimp [p]; linarith
  have pq : p<1 := by dsimp [p]; linarith
  let ρ := degreeCoefficient S p
  have rp : 0<ρ := coefficient_pos S fit.le pp pq
  let A := fun j : ℕ=>(coefficient m 0 (a*j+t):ℝ)
  let B := fun j : ℕ=>(coefficient m 0 (a*j+t-1):ℝ)
  obtain ⟨C,param⟩ := Thin.scale_parameters a t k ap ep rp S.J.card A B
  obtain ⟨N,color⟩ := blue_regular S fit η ep (by linarith)
  refine ⟨C,fun T D₀=>?_⟩
  let L := k*(4*T+9)
  obtain ⟨D,large,scales⟩ := param L D₀
  refine ⟨D,large,?_⟩
  filter_upwards [scales,eventually_ge_atTop N,eventually_ge_atTop (2*m)] with n s nN nm
  obtain ⟨blue,layer,many,degree⟩ := color n nN
  let E := copies S blue
  let K := expectedDegree S n p
  let G := costs S k L C D blue E
  let q := Thin.fraction η D K
  let R := fun z : Finset (Fin n)=>((rootScope S E z).card:ℝ)
  have regular : ρ*(n:ℝ)^a≤K := degree_lower S fit.le nm pp.le pq.le
  have nn : (0:ℝ)<n := by exact_mod_cast s.npos
  have kp : 0<K := (mul_pos rp (pow_pos nn _)).trans_le regular
  have root (z) (hz : z∈blue) : |R z-K|≤K/quarterRoot n := by
    simpa only [R,E,rootScope_copies,K,p] using degree z hz
  have adm (f) (hf : f∈E) : Admissible S blue f := (mem_filter.mp hf).2
  have double : ∑z∈blue,R z=(E.card:ℝ)*S.J.card := by
    dsimp only [R]
    exact_mod_cast (root_sum adm)
  have sq := s.sample ep es rp regular
  have dp : (0:ℝ)<D := by exact_mod_cast s.dpos
  obtain ⟨U,ue,sel⟩ := Thin.select G D E sq.1 sq.2 (η*D) (mul_pos ep dp)
    (fun z _ f hf=>by simp only [G,costs,rootScope,mem_filter] at hf; exact hf.1) (fun z hz=>Thin.scaled_degree ep es kp (s.accuracy ep kp.le (root z hz)).2)
    (fun _ _ _ h=>⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
    (fun j _=>Nat.mul_pos s.cpos (pow_pos s.dpos _))
    (fun _ _ _ h=>⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
  apply pruned_of_retained fit.le (by omega) hk strict girth blue E adm D T C δ U ue
  apply Thin.plentiful_after_pruning s ep es diff rp (Nat.cast_nonneg _) (by omega) regular blue R many _ root double
    (fun j _=>Nat.cast_nonneg _) (fun j _=>Nat.cast_nonneg _) (F:=fun j=>((conflictsOf S k j E).card:ℝ))
    (W:=fun j=>((hazardsOf t j E).card:ℝ))
  · intro j hj
    dsimp only [A,a,m]
    exact_mod_cast (conflicts_count E s.npos (mem_Icc.mp hj).1 fit.le (by omega) strict)
  · intro j hj
    dsimp only [B,a,m]
    exact_mod_cast (hazards_count E s.npos j t)
  · simpa only [G,costs,L,R,Nat.cast_mul,Nat.cast_pow] using sel
  · simpa using card_le_card layer

end
end BrownErdosSos.Packing
