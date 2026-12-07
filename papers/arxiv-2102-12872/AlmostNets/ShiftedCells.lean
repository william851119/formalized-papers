import AlmostNets.PolynomialCRT

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section

variable {q t d : ℕ} [Fact q.Prime] (p : Fin d → Radix q t) (k : Fin d → ℕ)

private def highCoefficients (l m : ℕ) (f : Poly q) : Fin (m-l) → ZMod q :=
  fun i => f.coeff (l+i.val)

/-- Adjoin the high coefficients to the Chinese-remainder residues, allowing
both extra dimensions of coefficients and any translate of the sample space. -/
def shiftedCellsEquiv (hp : CoprimeRadices p) {m : ℕ} (hm : canonicalLevel t k≤m)
    (h : Poly q) : ↥(boundedPolys q m) ≃ BlockAddresses q t k ×
      (Fin (m-canonicalLevel t k) → ZMod q) := by
  apply Equiv.ofBijective (fun f : ↥(boundedPolys q m) => (cellAddress p k (h+f), highCoefficients (canonicalLevel t k) m f))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro f g same
    have ea := congrArg Prod.fst same
    have eh := congrArg Prod.snd same
    have dv : modulus p k ∣ (f:Poly q)-g := by
      simpa only [add_sub_add_left_eq_sub] using (cellAddress_eq_iff p k hp (h+f) (h+g)).mp ea
    apply Subtype.ext
    by_contra ne
    have lo := degree_le_of_dvd dv (sub_ne_zero.mpr ne)
    rw [degree_eq_natDegree (modulus_ne_zero p k),modulus_natDegree] at lo
    apply (not_lt_of_ge lo)
    rw [degree_lt_iff_coeff_zero]
    intro j lj
    rw [coeff_sub,sub_eq_zero]
    by_cases jm : j<m
    · have e := congrFun eh (⟨j-canonicalLevel t k,by omega⟩ : Fin (m-canonicalLevel t k))
      simpa only [highCoefficients,Nat.add_sub_of_le lj] using e
    · have hz : ∀ (x : ↥(boundedPolys q m)), (x:Poly q).coeff j=0 := by
        intro x
        exact (degree_lt_iff_coeff_zero _ _).mp (mem_boundedPolys.mp x.property) _ (by omega)
      rw [hz f,hz g]
  · simp only [Fintype.card_coe,boundedPolys_card,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,Fintype.card_pi,←pow_mul,Finset.prod_pow_eq_pow_sum]
    rw [←pow_add]
    congr 1
    change m=canonicalLevel t k+(m-canonicalLevel t k)
    omega

@[simp] theorem shiftedCellsEquiv_fst (hp : CoprimeRadices p) {m : ℕ} (hm : canonicalLevel t k≤m)
    (h : Poly q) (f) : (shiftedCellsEquiv p k hp hm h f).1=cellAddress p k (h+f) := rfl

variable {p k}

def extendedBlocks (t s : ℕ) := s/t+1

def extraDigits (t s : ℕ) := t-s%t

theorem extendedBlocks_depth {t : ℕ} (ht : 0<t) (s : ℕ) :
    t*extendedBlocks t s=s+extraDigits t s := by
  have h := Nat.mod_add_div s t
  have l := Nat.mod_lt s ht
  unfold extendedBlocks extraDigits
  rw [Nat.mul_add,Nat.mul_one]
  omega

def splitBlockAddress (q : ℕ) [NeZero q] {t : ℕ} (ht : 0<t) (s : ℕ) :
    Fin ((q^t)^(extendedBlocks t s)) ≃ Fin (q^s) × Fin (q^(extraDigits t s)) :=
  (finCongr (by rw [←pow_mul,extendedBlocks_depth ht,pow_add])).trans finProdFinEquiv.symm

private theorem first_split (q : ℕ) [NeZero q] {t : ℕ} (ht : 0<t) (s : ℕ) (x) :
    ((splitBlockAddress q ht s x).1 : ℕ)=x.val/q^(extraDigits t s) := rfl

theorem Radix.coordinate_short_cell (a : Radix q t) (s : ℕ) (j : Fin (q^s)) (f : Poly q) :
    a.coordinate f ∈ Set.Ico ((j:ℝ)/(q:ℝ)^s) (((j:ℝ)+1)/(q:ℝ)^s) ↔
    (splitBlockAddress q a.positive s ⟨a.blockPrefix (extendedBlocks t s) f,a.prefix_lt _ _⟩).1=j := by
  have qp : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  let K := extendedBlocks t s
  let S := q^(extraDigits t s)
  let v := a.blockPrefix K f
  have s₀ : 0<S := pow_pos (Fact.out : q.Prime).pos _
  have en : t*K=s+extraDigits t s := extendedBlocks_depth a.positive _
  have realS : (S:ℝ)=(q:ℝ)^(extraDigits t s) := by simp [S]
  have fac : ((q:ℝ)^t)^K=(q:ℝ)^s*S := by rw [←pow_mul,en,pow_add,realS]
  obtain ⟨lo,hi⟩ := a.coordinate_prefix K f
  change (v:ℝ) ≤ _ at lo
  change _ < (v:ℝ)+1 at hi
  rw [fac,←mul_assoc] at lo hi
  rw [Set.mem_Ico,div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity),Fin.ext_iff,first_split]
  change _ ↔ v/S=j.val
  have sp : (0:ℝ)<S := by exact_mod_cast s₀
  constructor
  · rintro ⟨l,u⟩
    have l' := mul_le_mul_of_nonneg_right l sp.le
    have u' := mul_lt_mul_of_pos_right u sp
    have v₀ : j.val*S<v+1 := by exact_mod_cast l'.trans_lt hi
    have v₁ : v<(j.val+1)*S := by exact_mod_cast lo.trans_lt u'
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul s₀).mpr v₁)
    · exact (Nat.le_div_iff_mul_le s₀).mpr (by omega)
  · rintro e
    have lower : j.val*S≤v := (Nat.le_div_iff_mul_le s₀).mp e.ge
    have upper : v<(j.val+1)*S := (Nat.div_lt_iff_lt_mul s₀).mp (by omega)
    have l' : (j:ℝ)*S ≤ v := by exact_mod_cast lower
    have u' : (v:ℝ)+1 ≤ ((j:ℝ)+1)*S := by exact_mod_cast upper
    exact ⟨(le_of_mul_le_mul_right (l'.trans lo) sp),
      (lt_of_mul_lt_mul_right (hi.trans_le u') sp.le)⟩

end
end AlmostNets
