import EmptyBoxes.Preprocessing

namespace EmptyBoxes
open Finset

/-- Expanding the precomputed starts produces the input integers for the first
stage, using intervals of length n/γ³. -/
def inputIndices {d : ℕ} (p : Fin d → ℕ) (s : ℕ) : Finset ℕ :=
  ((preprocess p) ×ˢ range (2*s*(∏ i,p i)^8)).image (fun z => s*z.1+z.2)

theorem inputIndices_card {d : ℕ} (p : Fin d → ℕ) (s : ℕ) (hg : 16≤∏ i,p i) :
    ((inputIndices p s).card:ℝ) ≤ 900*Real.log ((∏ i,p i:ℕ):ℝ)*budget (∏ i,p i) s := by
  let g := ∏ i,p i
  have cnt : (inputIndices p s).card ≤ (preprocess p).card*(2*s*g^8) := by
    apply card_image_le.trans_eq
    rw [card_product,card_range]
  have h := (preprocess_spec p hg).1
  calc _ ≤ ((preprocess p).card:ℝ)*(2*s*(g:ℝ)^8) := by exact_mod_cast cnt
       _ ≤ (900*(g:ℝ)^3*Real.log g)*(2*s*(g:ℝ)^8) := by gcongr
       _ = _ := by simp only [budget,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; dsimp [g]; ring

theorem inputIndices_hit {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime)
    (hinj : Function.Injective p) (hg : 16≤∏ i,p i) {s : ℕ} (hs : 0<s)
    (G : GoodPair p (budget (∏ i,p i) s)) :
    ∃ u∈inputIndices p s, G.Mem (halton p hp u) := by
  let g := ∏ i,p i
  let t := G.typeCode hs hp hinj
  let T := G.descriptor hp hinj
  let A := G.start hp hinj
  let D := G.step
  have hg0 : 0<g := by change 16≤g at hg; omega
  have low : 2*s*g^8≤D := G.step_lower (fun i => (hp i).pos) hs rfl
  have sep : g^8≤typeD t := by
    rw [show typeD t=_ from G.typeD_code hs hp hinj]
    change g^8≤roundedD s D
    have := roundedD_lower hs low
    omega
  have cand : (t,T)∈candidates p := mem_filter.mpr ⟨mem_univ _,sep,G.claim4 hs hp hinj hg⟩
  obtain ⟨x,hx,hit⟩ := (preprocess_spec p hg).2.2 _ cand
  have xlt := (preprocess_spec p hg).2.1 x hx
  obtain ⟨_,y,hy,hxy,hw⟩ := mem_filter.mp hit
  obtain ⟨_,k,hk,eq⟩ := (representative_spec t T y).mp hy
  have q : s*y=s*roundedA g s A+k*(s*roundedD s D) := by
    rw [eq,G.typeA_code hs hp hinj,G.typeD_code hs hp hinj]
    ring
  have lo := Nat.mul_le_mul_left s hxy
  have hi := Nat.mul_lt_mul_of_pos_left hw hs
  rw [q] at lo hi
  rw [Nat.mul_add] at hi
  have xlt' : s*x<budget g s*g^4 := by
    calc _ < s*(2*g^15) := Nat.mul_lt_mul_of_pos_left xlt hs
         _ = _ := by unfold budget; ring
  have transfer := claim3 (g:=g) (A:=A) (D:=D) (by omega) hs low xlt' ⟨lo,hi⟩
  refine ⟨A+k*D,?_,(G.descriptor_spec hp hinj k).mpr hk⟩
  apply mem_image.mpr
  refine ⟨(x,A+k*D-s*x),mem_product.mpr ⟨hx,mem_range.mpr ?_⟩,?_⟩
  · change A+k*D-s*x<2*s*g^8
    omega
  · simpa only [Prod.fst,Prod.snd] using Nat.add_sub_of_le transfer.1

/-- First-stage hitting set, valid at every paper budget divisible by 2γ¹¹.
All the integer parameters and the radical-inverse coordinates are deterministic. -/
theorem firstStage {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hg : 16 ≤ ∏ i,p i) {n : ℕ}
    (hn : 0<n) (hdiv : 2*(∏ i,p i)^11 ∣ n) :
    ∃ P : Finset (Point d), (∀ x∈P,inCube x) ∧
      (P.card:ℝ) ≤ 900*Real.log ((∏ i,p i:ℕ):ℝ)*n ∧
      ∀ G : GoodPair p n, ∃ x∈P, G.Mem x := by
  classical
  obtain ⟨s,eq⟩ := hdiv
  have hs : 0<s := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
  have eq' : n=budget (∏ i,p i) s := eq.trans (by unfold budget; ring)
  clear eq
  subst n
  let P := (inputIndices p s).image (halton p hp)
  refine ⟨P,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact halton_inCube _ _ _
  · exact (show (P.card:ℝ)≤(inputIndices p s).card by exact_mod_cast card_image_le).trans (inputIndices_card p s hg)
  · intro G
    obtain ⟨u,hu,h⟩ := inputIndices_hit p hp hinj hg hs G
    exact ⟨halton p hp u,mem_image_of_mem _ hu,h⟩

end EmptyBoxes
