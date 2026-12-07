import AlmostNets.GoodPairs
import AlmostNets.TruncatedTypes
import AlmostNets.BlockSampling
import AlmostNets.BoxPreimages

namespace AlmostNets
open Polynomial Finset
open scoped Classical
noncomputable section
variable {q d t : ℕ} [Fact q.Prime]
variable (p : Fin d → Radix q t) (hp : CoprimeRadices p) (B : BasicBox q d)

def compressedTarget (n : ℕ) (T : Poly q × Poly q) (c : Descriptor q t d) : Finset (Poly q) :=
  (boundedPolys q (n+d*t)).filter fun y => ∃ g, accepts p c g ∧ y=T.1+g*T.2

def boxType (n : ℕ) := truncatedType n (d*t) (goodA p hp B) (goodD p B)
def boxTarget (n : ℕ) := compressedTarget p n (boxType p hp B n) (boxDescriptor p hp B)

theorem box_degrees (ht : 0<t) {n : ℕ} (hn : B.level=n) :
    (goodA p hp B).degree < (goodD p B).degree ∧ (goodD p B).degree≤n ∧
      n-d*t≤(goodD p B).natDegree := by
  have := B.coarseLevel_bounds ht
  have hz := modulus_ne_zero p (B.whole t)
  dsimp only [goodD]
  rw [degree_eq_natDegree hz,modulus_natDegree]
  refine ⟨mem_degreeLT.mp ((canonicalEquiv p (B.whole t) hp).symm (B.coarseAddress t)).property,?_,?_⟩
  · exact_mod_cast (show canonicalLevel t (B.whole t)≤n by omega)
  · have le : d*(t-1)≤d*t := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    omega

theorem boxType_second (ht : 0<t) (hd : 0<d) {n : ℕ} (hn : B.level=n) :
    (boxType p hp B n).2≠0 ∧ (boxType p hp B n).2.natDegree=(goodD p B).natDegree := by
  have bounds := (box_degrees p hp B ht hn).2.2
  have hK : 0<d*t := Nat.mul_pos hd ht
  have h : (boxType p hp B n).2.degree=(goodD p B).degree :=
    highPart_degree_eq _ (modulus_ne_zero p _) (by omega)
  refine ⟨fun z => ?_,natDegree_eq_natDegree h⟩
  rw [z,degree_zero,eq_comm,degree_eq_bot] at h
  exact modulus_ne_zero p (B.whole t) h

private theorem blockHits_mem {G : Type*} [AddCommGroup G] {u h : G} {K Y : Finset G} :
    u∈blockHits K Y h ↔ u∈Y ∧ u-h∈K := Finset.mem_filter

private def parameters (h : Poly q) (m : ℕ) := {g : Poly q //
    accepts p (boxDescriptor p hp B) g ∧ (goodA p hp B+g*goodD p B-h).degree<m}

private def originalFiber (h : Poly q) (m : ℕ) :
    parameters p hp B h m ≃ {u : ↥(boundedPolys q m) // radicalPoint p (h+u)∈B.carrier} := by
  let A := goodA p hp B
  let D := goodD p B
  let build (g : parameters p hp B h m) :
      {u : ↥(boundedPolys q m) // radicalPoint p (h+u) ∈ B.carrier} :=
    ⟨⟨A+g.val*D-h, mem_boundedPolys.mpr g.property.2⟩,by
      dsimp only
      rw [add_sub_cancel]
      exact (boxDescriptor_spec p hp B g.val).2 g.property.1⟩
  apply Equiv.ofBijective build
  constructor
  · intro g j e
    have h' := congrArg (fun u => (u.val.val : Poly q)) e
    change A+g.val*D-h=A+j.val*D-h at h'
    exact Subtype.ext (mul_right_cancel₀ (modulus_ne_zero p _) (add_left_cancel (sub_left_inj.mp h')))
  · intro u
    have addr := ((mem_box_iff_digits p B _).mp u.property).1
    obtain ⟨g,eq⟩ := (canonical_preimage p _ hp _ _).mp addr
    change h+u.val.val=A+g*D at eq
    have e : A+g*D-h=u.val.val := by rw [←eq,add_sub_cancel_left]
    refine ⟨⟨g,?_,?_⟩,?_⟩
    · apply (boxDescriptor_spec p hp B g).mp
      change radicalPoint p (A+g*D)∈B.carrier
      rw [←eq]
      exact u.property
    · rw [e]
      exact mem_boundedPolys.mp u.val.property
    · apply Subtype.ext
      exact Subtype.ext e

private def compressedFiber (ht : 0<t) (hd : 0<d) {n m : ℕ} (hn : B.level=n)
    (low : n-d*t≤m) (cap : m≤n+d*t) (h : Poly q) (hh : h∈boundedPolys q (n+d*t)) :
    parameters p hp B h m ≃ ↥(blockHits (boundedPolys q m) (boxTarget p hp B n) h) := by
  let T := boxType p hp B n
  let A := goodA p hp B
  let D := goodD p B
  obtain ⟨aD,Dn,dD⟩ := box_degrees p hp B ht hn

  have same (g : Poly q) : (A+g*D-h).degree<m ↔ (T.1+g*T.2-h).degree<m :=
    truncated_type_hit_at_all low cap A D g h (Nat.mul_pos hd ht) (aD.trans_le Dn) dD
      (modulus_ne_zero p _) (mem_boundedPolys.mp hh)
  let build (g : parameters p hp B h m) :
      ↥(blockHits (boundedPolys q m) (boxTarget p hp B n) h) :=
    ⟨T.1+g.val*T.2,by
      have hit := (same g.val).mp g.property.2
      apply blockHits_mem.mpr
      refine ⟨mem_filter.mpr ⟨mem_boundedPolys.mpr ?_,g.val,g.property.1,rfl⟩,mem_boundedPolys.mpr hit⟩
      rw [show T.1+g.val*T.2=(T.1+g.val*T.2-h)+h by simp]
      exact (degree_add_le ..).trans_lt (max_lt (hit.trans_le (by exact_mod_cast cap)) (mem_boundedPolys.mp hh))⟩
  apply Equiv.ofBijective build
  constructor
  · intro g j e
    have h' := congrArg Subtype.val e
    change T.1+g.val*T.2=T.1+j.val*T.2 at h'
    exact Subtype.ext (mul_right_cancel₀ (boxType_second p hp B ht hd hn).1 (add_left_cancel h'))
  · intro y
    obtain ⟨yb,yh⟩ := blockHits_mem.mp y.property
    obtain ⟨g,accept,eq⟩ := (mem_filter.mp yb).2
    have eh : (T.1+g*T.2-h).degree<m := by rw [←eq]; exact mem_boundedPolys.mp yh
    exact ⟨⟨g,accept,(same g).mpr eh⟩,Subtype.ext eq.symm⟩

theorem true_compressed_count_all (ht : 0<t) (hd : 0<d) {n m : ℕ} (hn : B.level=n)
    (low : n-d*t≤m) (cap : m≤n+d*t) (h : Poly q) (hh : h∈boundedPolys q (n+d*t)) :
    Fintype.card {u : ↥(boundedPolys q m) // radicalPoint p (h+u)∈B.carrier}
      = (blockHits (boundedPolys q m) (boxTarget p hp B n) h).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr
    ((originalFiber p hp B h m).symm.trans (compressedFiber p hp B ht hd hn low cap h hh))

theorem true_compressed_count (ht : 0<t) (hd : 0<d) {n m : ℕ} (hn : B.level=n)
    (_high : 2*(d*t)≤n) (low : n-d*t≤m) (cap : m≤n+d*t) (h : Poly q) (hh : h∈boundedPolys q (n+d*t)) :
    Fintype.card {u : ↥(boundedPolys q m) // radicalPoint p (h+u)∈B.carrier}
      = (blockHits (boundedPolys q m) (boxTarget p hp B n) h).card :=
  true_compressed_count_all p hp B ht hd hn low cap h hh

theorem boxTarget_card_all (ht : 0<t) (hd : 0<d) {n : ℕ} (hn : B.level=n) :
    (boxTarget p hp B n).card=q^(d*t) := by
  have zero_mem : (0 : Poly q)∈boundedPolys q (n+d*t) := by
    apply mem_boundedPolys.mpr
    rw [degree_zero]
    exact WithBot.bot_lt_coe _
  have eq := true_compressed_count_all p hp B ht hd hn (m:=n+d*t) (by omega) le_rfl 0 zero_mem
  have hits : blockHits (boundedPolys q (n+d*t)) (boxTarget p hp B n) 0=boxTarget p hp B n :=
    by
      ext y
      rw [blockHits_mem,sub_zero,and_iff_left_iff_imp]
      exact fun hu => (Finset.mem_filter.mp hu).1
  rw [hits] at eq
  exact eq.symm.trans (by simpa using good_box_count p hp ht n B hn)

theorem boxTarget_card (ht : 0<t) (hd : 0<d) {n : ℕ} (hn : B.level=n) (_high : 2*(d*t)≤n) :
    (boxTarget p hp B n).card=q^(d*t) :=
  boxTarget_card_all p hp B ht hd hn

end
end AlmostNets
