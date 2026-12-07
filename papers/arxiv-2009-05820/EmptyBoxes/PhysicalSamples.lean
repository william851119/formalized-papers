import EmptyBoxes.Sampling

namespace EmptyBoxes
open Finset

/-- The original type (rounded offset and step) before integer normalization. -/
def physicalTarget {d : ℕ} {p : Fin d → ℕ} (s : ℕ)
    (z : TypeCode (∏ i,p i) × Descriptor p) :=
  (representative z.1 z.2).image (fun y => s*y)

def physicalWindows {d : ℕ} {p : Fin d → ℕ} (s : ℕ)
    (z : TypeCode (∏ i,p i) × Descriptor p) :=
  hitStarts (s*(2*(∏ i,p i)^15)) (s*(∏ i,p i)^8) (physicalTarget s z)

theorem physicalTarget_spec {d : ℕ} {p : Fin d → ℕ} {s : ℕ} (hs : 0<s)
    (z : TypeCode (∏ i,p i) × Descriptor p) (y : ℕ) :
    y∈physicalTarget s z ↔ y<s*(2*(∏ i,p i)^15) ∧
      ∃ k, accepts z.2 k ∧ y=s*typeA z.1+k*(s*typeD z.1) := by
  constructor
  · intro hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨lt,k,hk,eq⟩ := (representative_spec _ _ _).mp ha
    exact ⟨Nat.mul_lt_mul_of_pos_left lt hs,k,hk,by rw [eq]; ring⟩
  · rintro ⟨lt,k,hk,rfl⟩
    have eq : s*(typeA z.1+k*typeD z.1)=s*typeA z.1+k*(s*typeD z.1) := by ring
    rw [←eq] at lt
    exact mem_image.mpr ⟨_,(representative_spec _ _ _).mpr ⟨Nat.lt_of_mul_lt_mul_left lt,k,hk,rfl⟩,eq⟩

/-- Claim 5: all integer left endpoints in [0,nγ⁴) are available, and the
integer testing window has length n/(2γ³). The count is the probability
bound 1/(32γ³) after division by the size of the uniform sample space. -/
theorem claim5 {d : ℕ} {p : Fin d → ℕ} {s : ℕ} (hs : 0<s)
    {z : TypeCode (∏ i,p i) × Descriptor p} (hz : z∈candidates p) :
    s*(2*(∏ i,p i)^15) ≤ (32*(∏ i,p i)^3)*(physicalWindows s z).card := by
  obtain ⟨_,sep,count⟩ := mem_filter.mp hz
  have sz : (physicalTarget s z).card=(representative z.1 z.2).card := by
    apply Finset.card_image_of_injective
    exact fun _ _ e => Nat.eq_of_mul_eq_mul_left hs e
  apply window_probability
  · exact fun y hy => ((physicalTarget_spec hs _ _).mp hy).1
  · intro y hy w hw lt
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    have h := (Nat.add_le_add_left sep a).trans (representative_sep z.1 z.2 ha hb (Nat.lt_of_mul_lt_mul_left lt))
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left s h
  · rwa [sz]

/-- The uniform independent sampling step of §3 on its original integer domain.
The union includes all classes of good pairs and has at most γ²⁸ members. -/
theorem physical_independent_samples {d : ℕ} (p : Fin d → ℕ) (hg : 16≤∏ i,p i)
    {s : ℕ} (hs : 0<s) :
    let g := ∏ i,p i
    let K := ⌊900*(g:ℝ)^3*Real.log g⌋₊
    ∃ f : Fin K → ℕ, (∀ i, f i<budget g s*g^4) ∧
      ∀ z∈candidates p, ∃ i, f i∈physicalWindows s z := by
  let g := ∏ i,p i
  let K := ⌊900*(g:ℝ)^3*Real.log g⌋₊
  have gr : 0<g := by change 16≤g at hg; omega
  have qpos : 0<32*g^3 := by positivity
  have mpos : 0<s*(2*g^15) := by positivity
  have eq : budget g s*g^4=s*(2*g^15) := by unfold budget; ring
  dsimp only
  change ∃ f : Fin K → ℕ, (∀ i,f i<budget g s*g^4) ∧ _
  rw [eq]
  apply uniform_samples (candidates p) (physicalWindows s) mpos qpos
  · intro z hz
    exact ⟨filter_subset _ _,claim5 hs hz⟩
  · have cnt : ((candidates p).card:ℝ) ≤ (g:ℝ)^28 := by
      exact_mod_cast ((candidates p).card_le_univ.trans (claim9 p hg))
    have q : (1:ℝ)≤(32*g^3:ℕ) := by exact_mod_cast qpos
    have fac : 0≤1-1/((32*g^3:ℕ):ℝ) := by rw [sub_nonneg,div_le_one (by positivity)]; exact q
    apply (mul_le_mul_of_nonneg_left cnt (pow_nonneg fac K)).trans_lt
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using sample_estimate hg

end EmptyBoxes
