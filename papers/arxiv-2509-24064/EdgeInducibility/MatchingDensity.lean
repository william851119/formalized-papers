import EdgeInducibility.HostFamilies

namespace EdgeInducibility
open Finset SimpleGraph Filter Real
open scoped Classical Topology
noncomputable section

private def orientedEmbedding {k n : ℕ} (f : Fin k ↪ Fin n) (flip : Fin k → Bool) :
    matchingHost k ↪g matchingHost n where
  toFun v := (f v.1,xor v.2 (flip v.1))
  inj' := by
    rintro ⟨v,i⟩ ⟨u,j⟩ eq
    change (f v,xor i (flip v))=(f u,xor j (flip u)) at eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    obtain rfl := f.injective h₁
    cases i <;> cases j <;> cases flip v <;> simp_all
  map_rel_iff' := by
    rintro ⟨v,i⟩ ⟨u,j⟩
    change (f v=f u ∧ xor i (flip v)≠xor j (flip u)) ↔ (v=u ∧ i≠j)
    by_cases h : v=u
    · subst u; cases i <;> cases j <;> cases flip v <;> simp
    · simp [h,f.injective.ne h]

private theorem oriented_count (k n : ℕ) :
    n.descFactorial k*2^k≤labelled (matchingHost k) (matchingHost n) := by
  let incl : ((Fin k ↪ Fin n) × (Fin k → Bool)) ↪ (matchingHost k ↪g matchingHost n) :=
    ⟨fun p => orientedEmbedding p.1 p.2,by
      rintro ⟨f,s⟩ ⟨g,t⟩ eq
      have same (v : Fin k) := congrArg (fun e : matchingHost k ↪g matchingHost n => e (v,false)) eq
      apply Prod.ext
      · exact Function.Embedding.ext fun v => congrArg Prod.fst (same v)
      · funext v
        simpa [orientedEmbedding] using congrArg Prod.snd (same v)⟩
  simpa [labelled,Fintype.card_embedding_eq] using Fintype.card_le_of_embedding incl

/-- Section 5.1. A disjoint union of k edges has edge inducibility one. -/
theorem matching_density (k : ℕ) : edgeInducibility (matchingHost k)=1 := by
  let G := matchingHost k
  have noIsolates (v : Fin k × Bool) : ∃ u,G.Adj v u :=
    ⟨(v.1,!v.2),rfl,by change v.2≠ !v.2; cases v.2 <;> decide⟩
  have frac : fractionalNumber G=k := by simpa using fractional_paired G (fun _ => ⟨rfl,Bool.false_ne_true⟩)
  apply le_antisymm (corollary2_9 G noIsolates).2
  apply host_sequence_lower G noIsolates id tendsto_id _ (descFactorial_ratio k)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have bound := (Nat.cast_le.mpr (oriented_count k m) :
    ((m.descFactorial k*2^k:ℕ):ℝ)≤labelled G (matchingHost m))
  have cmp := bound.trans (host_lower G (matchingHost m) noIsolates)
  rw [matchingHost_edges,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at cmp
  simp only [id_eq,frac,rpow_natCast,mul_pow]
  have mp : (0:ℝ)<m := Nat.cast_pos.mpr hm
  apply (div_le_div_iff₀ (pow_pos mp _) (mul_pos (pow_pos (by norm_num) _) (pow_pos mp _))).mpr
  calc
    _ = ((m.descFactorial k:ℝ)*2^k)*(m:ℝ)^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cmp (pow_nonneg mp.le _)

end
end EdgeInducibility
