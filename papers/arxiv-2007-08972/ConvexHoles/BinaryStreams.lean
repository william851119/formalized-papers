import ConvexHoles.ExactSequences

namespace ConvexHoles
open Set
open scoped Classical
noncomputable section

/-- Prescribed most-significant-first bits, including nonterminating
expansions of dyadic endpoints. -/
def streamWord (d : ℕ → Bool) : (m : ℕ) → BinaryWord m
  | 0 => 0
  | m+1 => ⟨2*(streamWord d m).val + (d m).toNat, by
      have h := (streamWord d m).isLt
      rw [pow_succ]
      cases dd : d m <;> simp <;> omega⟩

theorem stream_prefix (d : ℕ → Bool) {k m : ℕ} (fit : k≤m) :
    (streamWord d m).val / 2^(m-k) = (streamWord d k).val := by
  induction m,fit using Nat.le_induction with
  | base => simp
  | succ m hk ih =>
    have fac : 2^(m+1-k) = 2*2^(m-k) := by rw [show m+1-k=m-k+1 by omega,pow_succ']
    rw [fac,←Nat.div_div_eq_div_mul,show (streamWord d (m+1)).val/2=(streamWord d m).val by
      change (2*(streamWord d m).val+(d m).toNat)/2=_
      cases d m <;> simp [Nat.mul_comm] <;> omega]
    exact ih

private theorem word_interval (d : ℕ → Bool) {k m : ℕ} (fit : k≤m) :
    binaryFraction (streamWord d k).val k ≤ binaryFraction (streamWord d m).val m ∧
    binaryFraction (streamWord d m).val m < binaryFraction ((streamWord d k).val+1) k := by
  let p : Prefix := ⟨k,streamWord d k⟩
  have mem : p.Contains (binaryFraction (streamWord d m).val m) :=
    (word_mem_iff p fit _).mpr (stream_prefix d fit)
  simpa only [p,Prefix.Contains,binaryFraction,Nat.cast_add,Nat.cast_one] using mem

/-- The real number with the given expansion, realized as the supremum of
its finite binary truncations. -/
def streamValue (d : ℕ → Bool) : ℝ := sSup (range (fun m => binaryFraction (streamWord d m).val m))

theorem stream_encloses (d : ℕ → Bool) (m : ℕ) :
    binaryFraction (streamWord d m).val m ≤ streamValue d ∧
      streamValue d ≤ binaryFraction ((streamWord d m).val+1) m := by
  let f := fun k => binaryFraction (streamWord d k).val k
  have bound (k : ℕ) : f k ≤ binaryFraction ((streamWord d m).val+1) m := by
    rcases le_total m k with h|h
    · exact (word_interval d h).2.le
    · exact (word_interval d h).1.trans (word_interval d (le_refl m)).2.le
  have ub : ∀ x∈range f, x ≤ binaryFraction ((streamWord d m).val+1) m := by
    rintro _ ⟨k,rfl⟩; exact bound k
  exact ⟨le_csSup ⟨_,ub⟩ (mem_range_self m),csSup_le (range_nonempty f) ub⟩

theorem stream_half_open (d : ℕ → Bool) (hz : ∃ j, d j=false) :
    0≤streamValue d ∧ streamValue d<1 := by
  obtain ⟨j,hj⟩ := hz
  have lo := (stream_encloses d 0).1
  have hi := (stream_encloses d (j+1)).2
  refine ⟨by simpa [streamWord,binaryFraction] using lo,hi.trans_lt ?_⟩
  rw [binaryFraction,div_lt_one (by positivity)]
  have h : (streamWord d (j+1)).val+1 < 2^(j+1) := by
    have lim := (streamWord d j).isLt
    simp only [streamWord,hj,Bool.toNat_false,Nat.add_zero,pow_succ]
    omega
  exact_mod_cast h

def expansionOfStreams {s : ℕ} (D : ℕ → Fin s → ℕ → Bool)
    (hz : ∀ n i, ∃ j, D n i j=false) : BinaryExpansion s where
  point n i := streamValue (D n i)
  word m n i := streamWord (D n i) m
  coherent fit n i := stream_prefix (D n i) fit
  cube n i := stream_half_open _ (hz n i)
  encloses m n i := stream_encloses (D n i) m

end
end ConvexHoles
