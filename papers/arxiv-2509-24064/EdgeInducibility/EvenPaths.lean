import EdgeInducibility.PathContract
import EdgeInducibility.PathUpper
import EdgeInducibility.ForgetBound
import EdgeInducibility.MatchingBounds

namespace EdgeInducibility
open Filter Real SimpleGraph
open scoped Topology Classical
noncomputable section

theorem ordinary_path_bound (t : ℕ) (ht : 2≤t) :
    vertexInducibility (pathGraph t)≤(t.factorial:ℝ)/(2*((t-1:ℕ):ℝ)^(t-1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have mp : 0<m := by omega
  let f := vertexExtremum (pathGraph (m+1))
  have cap (n : ℕ) : f n≤n.choose (m+1) := by
    obtain ⟨H,eq⟩ := vertexExtremum_attained (pathGraph (m+1)) n
    simpa only [f,←eq,Fintype.card_fin] using copies_le_choose (pathGraph (m+1)) H
  have finite : ∀ᶠ n:ℕ in atTop,(f n:ℝ)/(n:ℝ)^(m+1)≤1/(2*(m:ℝ)^m) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨H,eq⟩ := vertexExtremum_attained (pathGraph (m+1)) n
    have h := labelled_path_upper m mp H
    simp only [labelled_eq,path_aut (m+1) ht,eq,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
    have np : 0<(n:ℝ) := by exact_mod_cast hn
    have denom : 0<(m:ℝ)^m := by positivity
    rw [div_pow] at h
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm,one_mul,mul_one] using (le_div_iff₀ denom).mp
      (show (f n:ℝ)*2≤(n:ℝ)*(n:ℝ)^m/(m:ℝ)^m by simpa only [mul_div_assoc] using h)
  have h := limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n:ℕ=>
      show 0≤(f n:ℝ)/(n:ℝ)^(m+1) by positivity)) finite
  rw [limsup_choose_normalization _ f cap] at h
  have fac : (0:ℝ)<(m+1).factorial := by positivity
  have p := (div_le_iff₀ fac).mp h
  simpa only [vertexInducibility,f,Fintype.card_fin,Nat.succ_sub_one,one_div,div_eq_inv_mul,mul_one] using p

theorem even_path_bounds (t : ℕ) (ht : 2≤t) :
    1/((2:ℝ)^(t-1)*((t:ℝ)^t-t))≤edgeInducibility (pathGraph (2*t)) ∧
    edgeInducibility (pathGraph (2*t))≤1/((2:ℝ)^t*((t-1:ℕ):ℝ)^(t-1)) := by
  let L := localPath t
  have uniq := L.proposition4_9.mpr (localPath_acyclic t)
  have simple : L.SignedSimple := LocalGraph.contract_simple _
  have hk : 2≤Fintype.card (Fin t) := by simpa using ht
  have au : aut L.matched=2 := (aut_iso (evenPathIso t)).trans (path_aut _ (by omega))
  have hi := ((L.theorem4_12 simple uniq).2.trans (LocalGraph.inducibility_le_forget L))
  rw [show L.forget=pathGraph t from localPath_forget t] at hi
  have ub := hi.trans (ordinary_path_bound t ht)
  have lb := L.theorem1_5 simple uniq hk
  rw [Fintype.card_fin,au,edgeInducibility_iso (evenPathIso t)] at ub lb
  have gp := LocalGraph.powerGap_pos ht
  have tp : 0<((t-1:ℕ):ℝ) := by exact_mod_cast (show 0<t-1 by omega)
  have fp : 0<(t.factorial:ℝ) := by positivity
  constructor
  · apply le_trans _ lb
    rw [show (2:ℝ)^t=2^(t-1)*2 by rw [←pow_succ,show t-1+1=t by omega]]
    push_cast
    field_simp
    norm_num
  · push_cast at ub
    have uq := (le_div_iff₀ (show 0<2*((t-1:ℕ):ℝ)^(t-1) by positivity)).mp ub
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ fp
    convert uq using 1 <;> ring

/-- The lower bound is strictly larger than the conjectured value quoted
in the remark for every t at least two. -/
theorem even_path_comparison (t : ℕ) (ht : 2≤t) :
    1/((2:ℝ)^(t-1)*(2*t+1)^(t-1))<edgeInducibility (pathGraph (2*t)) := by
  apply lt_of_lt_of_le _ (even_path_bounds t ht).1
  have h : t≤2^(t-1) := by
    have g := Nat.lt_two_pow_self (n:=t-1)
    omega
  have tp : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hpow : (t:ℝ)^t ≤ (2*(t:ℝ))^(t-1) := by
    rw [mul_pow]
    calc (t:ℝ)^t = (t:ℝ)*(t:ℝ)^(t-1) := by rw [←pow_succ',show t-1+1=t by omega]
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hp : (2*(t:ℝ))^(t-1)≤(2*(t:ℝ)+1)^(t-1) := by gcongr; linarith
  apply one_div_lt_one_div_of_lt (mul_pos (by positivity) (LocalGraph.powerGap_pos ht))
  exact mul_lt_mul_of_pos_left (by linarith [hpow,hp]) (by positivity)

end
end EdgeInducibility
