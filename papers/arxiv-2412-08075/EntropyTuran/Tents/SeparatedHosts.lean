import EntropyTuran.Tents.Partition
import EntropyTuran.Tents.IntersectionPacking
import EntropyTuran.Extremal.Blowup

namespace EntropyTuran.Tents
open CliquePowers Finset Real Filter Extremal Spectral
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- A large block forces its side and the base into the same host edge.
The resulting coincidence between the apex and a base vertex contradicts
injectivity on the side containing that vertex. -/
theorem separated_tent_free {blocks : Finset (Finset (Fin k))} (P : BlockPartition blocks)
    (two : 2 ≤ blocks.card) {α : ℝ} {D : Finset (Fin k)} (hd : D ∈ blocks)
    (large : α*k < D.card) {G : Finset (Finset V)} (dst : Uniform G k)
    (sep : (G : Set (Finset V)).Pairwise (fun e f => ((e∩f).card:ℝ) < α*k)) :
    HomFree (singlePattern (extension (tentFaces blocks) k)) G := by
  apply (singlePattern_homFree ..).mpr
  rintro ⟨f,mapEdges⟩
  let g (u : Option (Fin k)) := f (.inl u)
  have hom := (proposition6_2 (tentFaces_sizes P two) dst g).mpr ⟨f,fun _ => rfl,mapEdges⟩
  have base := hom (baseFace k) ⟨_,mem_insert_self ..,Subset.rfl⟩
  have side (B) (hb : B ∈ blocks) := hom (apexFace B)
    ⟨_,mem_insert_of_mem (mem_image_of_mem _ hb),Subset.rfl⟩
  obtain ⟨e,he,inBase⟩ := base.2
  have size : ((baseFace k).image g).card=k := by rw [card_image_of_injOn base.1]; simp [baseFace]
  have eqBase : (baseFace k).image g = e := eq_of_subset_of_card_le inBase (by rw [dst e he,size])
  obtain ⟨s,hs,inSide⟩ := (side D hd).2
  let v (i : Fin k) := g (some i)
  have vi : Function.Injective v := by
    intro a b eq
    exact Option.some.inj (base.1 (by simp [baseFace]) (by simp [baseFace]) eq)
  have shared : D.image v ⊆ e∩s := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_inter.mpr ⟨inBase (mem_image_of_mem g (by simp [baseFace])),
      inSide (mem_image_of_mem g (by simpa [apexFace] using hi))⟩
  have count := card_le_card shared
  rw [card_image_of_injective _ vi] at count
  have same : e=s := by
    by_contra ne
    have small := sep he hs ne
    exact (not_lt_of_ge (Nat.cast_le.mpr count : (D.card:ℝ) ≤ (e∩s).card)) (small.trans large)
  have ap : g none ∈ (baseFace k).image g := by
    rw [eqBase,same]
    exact inSide (mem_image_of_mem g (by simp [apexFace]))
  obtain ⟨b,hb,coincide⟩ := mem_image.mp ap
  obtain ⟨j,_,rfl⟩ := mem_map.mp hb
  obtain ⟨B,hB,jB⟩ := P.cover j
  have inj := (side B hB).1
  have impossible : some j = none := inj (by simpa [apexFace] using jB) (by simp [apexFace]) coincide
  cases impossible

private theorem uniform_density_lower {k n : ℕ} (hn : 0<n) {A : Finset (Finset (Fin n))}
    (uniform : Uniform A k) {F : Family} (free : HomFree F A) :
    k.factorial*A.card/(n:ℝ)^k ≤ turanDensity F k := by
  let w (_ : Fin n) : ℝ := (n:ℝ)⁻¹
  have hp : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hw : w ∈ stdSimplex ℝ (Fin n) := ⟨fun _ => (inv_pos.mpr hp).le,by simp [w,hp.ne']⟩
  have weight : polynomial A k w = k.factorial*A.card/(n:ℝ)^k := by
    rw [unordered_polynomial A uniform]
    have each (e) (he : e∈A) : (∏ u∈e,w u) = ((n:ℝ)^k)⁻¹ := by simp [w,uniform e he]
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul]
    ring
  apply le_liminf_of_le
  · exact (isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall (extremalDensity_le_one F k))).isCoboundedUnder_ge
  · filter_upwards [eventually_ge_atTop k] with m hm
    rw [←weight]
    exact polynomial_le_extremal uniform free w hw hm

/-- Theorem 1.8. One threshold works simultaneously for all sufficiently
large ranks and all partitions whose largest block exceeds that threshold. -/
theorem theorem1_8 : ∃ α : ℝ, 1/2<α ∧ α<1 ∧ ∀ᶠ k : ℕ in atTop,
    ∀ blocks : Finset (Finset (Fin k)), BlockPartition blocks → 2 ≤ blocks.card →
    (∃ D ∈ blocks, α*k < D.card) →
    k.factorial/(k:ℝ)^k < turanDensity (singlePattern (extension (tentFaces blocks) k)) k := by
  obtain ⟨α,half,lt,en⟩ := exists_intersection_threshold
  refine ⟨α,half,lt,?_⟩
  filter_upwards [many_separated_edges half lt en,eventually_ge_atTop (1:ℕ)] with k packing hk
  obtain ⟨A,uniform,sep,many⟩ := packing
  intro blocks P two big
  obtain ⟨D,hd,large⟩ := big
  have free := separated_tent_free P two hd large uniform sep
  have lower := uniform_density_lower (by omega : 0<2*k) uniform free
  apply lt_of_lt_of_le _ lower
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have much : (2:ℝ)^k < (A.card:ℝ) := by exact_mod_cast many
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  apply (div_lt_div_iff₀ (pow_pos kp _) (mul_pos (by positivity) (pow_pos kp _))).mpr
  have fac : (0:ℝ)<k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  nlinarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left much fac) (pow_pos kp k)]

end
end EntropyTuran.Tents
