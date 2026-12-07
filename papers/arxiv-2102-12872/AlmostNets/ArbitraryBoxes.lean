import AlmostNets.BoxUnion
import AlmostNets.InnerMesh
import AlmostNets.TheoremOne

/-! A one-sided translate construction for the qualitative observation on p. 3
of Bukh–Chao, arXiv:2102.12872v3. The shifts here are all translates of a
scaled copy of a Theorem 1 net. The mean is computed using the cardinality of
their full union. The factor from the number of copies is displayed explicitly. -/

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

theorem arbitrary_box_translates (q d : ℕ) [Fact q.Prime] (hd : 2≤d)
    {η : ℝ} (ηpos : 0<η) (ηsmall : η<1) (h : ℕ) (hh : 4*(d:ℝ)/η < (q:ℝ)^h) :
    let H := (h+1)*d
    ∃ m : ℕ, 0<m ∧ (m:ℝ)≤400*boxEntropy q d/η^2 ∧
      ∀ n : ℕ, ∃ (P : Finset (Point d)) (hc : ∀ x∈P, HalfOpenCube x),
        IsAlmostNet q n m (η/2) P ∧
        (tiledSet (Fact.out (p:=q.Prime)).two_le H P hc).card=q^n*((q^H)^d*m) ∧
        ∀ a b : Fin d→ℝ, (∀ i, 0≤a i ∧ a i<b i ∧ b i≤1) → (∏ i,(b i-a i))=((q:ℝ)^n)⁻¹ →
          (1-η)*(((q^H)^d*m:ℕ):ℝ) ≤
            (boxPoints (tiledSet (Fact.out (p:=q.Prime)).two_le H P hc) a b).card := by
  have hq := (Fact.out (p:=q.Prime)).two_le
  have ep : 0<η/2 := half_pos ηpos
  have es : η/2<1/2 := by linarith
  obtain ⟨m,mp,upper,cost⟩ := rounded_multiplicity hq hd ep es.le
  refine ⟨m,mp,upper.trans_eq (by ring),?_⟩
  intro n
  obtain ⟨P,net,k,M,exactNet,_⟩ := sampled_radix_net (n:=n) hd mp ep es.le cost
  let hc := exact_halfOpen exactNet (by omega) (by omega)
  let H := (h+1)*d
  refine ⟨P,hc,net,?_,?_⟩
  · rw [tiledSet_card]
    have card : P.card=q^n*m := by exact_mod_cast net.size
    rw [card]; ring
  · intro a b side volume
    have half : 2*(d:ℝ)/(η/2)<(q:ℝ)^h := by convert hh using 1; ring
    obtain ⟨s,A,level,inside,room⟩ := inner_mesh_at hq (by omega) ep (by linarith) h half n a b side volume
    have low := tiled_box_from_mesh net hq (by omega) (by positivity) (by linarith) H hc a b s A level inside room
    change _ ≤ ((boxPoints (tiledSet hq H P hc) a b).card:ℝ)
    apply le_trans _ low
    push_cast
    have coeff : 1-η ≤ (1-η/2)*(1-η/2) := by nlinarith [sq_nonneg η]
    exact mul_le_mul_of_nonneg_right coeff (by positivity)

/-- The normalized multiplicity precedes the level n and is computed from the
actual cardinality of the point set. The parameter h can be any integer with
q^h>4d/η. -/
theorem arbitrary_box_lower (q d : ℕ) [Fact q.Prime] (hd : 2≤d)
    {η : ℝ} (ηpos : 0<η) (ηsmall : η<1) (h : ℕ) (hh : 4*(d:ℝ)/η < (q:ℝ)^h) :
    ∃ M : ℕ, 0<M ∧ (M:ℝ)≤((q:ℝ)^((h+1)*d))^d*(400*boxEntropy q d/η^2) ∧
      ∀ n : ℕ, ∃ Q : Finset (Point d), Q.card=q^n*M ∧
        (∀ x∈Q, HalfOpenCube x) ∧
        ∀ a b : Fin d→ℝ, (∀ i, 0≤a i ∧ a i<b i ∧ b i≤1) → (∏ i,(b i-a i))=((q:ℝ)^n)⁻¹ →
          (1-η)*(M:ℝ) ≤ (boxPoints Q a b).card := by
  have hq := (Fact.out (p:=q.Prime)).two_le
  obtain ⟨m,mp,upper,sets⟩ := arbitrary_box_translates q d hd ηpos ηsmall h hh
  let H := (h+1)*d
  refine ⟨(q^H)^d*m,by positivity,?_,?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left upper (by positivity)
  · intro n
    obtain ⟨P,hc,_,card,boxes⟩ := sets n
    exact ⟨tiledSet hq H P hc,card,tiledSet_cube hq H P hc,boxes⟩

/-- A fixed normalized multiplicity suffices for every level, for arbitrary
positive relative loss and every open axis-parallel box of the given volume. -/
theorem arbitrary_box_uniform (q d : ℕ) [Fact q.Prime] (hd : 2≤d)
    {η : ℝ} (ηpos : 0<η) (ηsmall : η<1) :
    ∃ M : ℕ, 0<M ∧ ∀ n : ℕ, ∃ Q : Finset (Point d), Q.card=q^n*M ∧
      (∀ x∈Q, HalfOpenCube x) ∧
      ∀ a b : Fin d→ℝ, (∀ i, 0≤a i ∧ a i<b i ∧ b i≤1) → (∏ i,(b i-a i))=((q:ℝ)^n)⁻¹ →
        (1-η)*(M:ℝ) ≤ (boxPoints Q a b).card := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (4*(d:ℝ)/η)
    (by exact_mod_cast (Fact.out (p:=q.Prime)).one_lt : 1<(q:ℝ))
  obtain ⟨M,mp,_,hM⟩ := arbitrary_box_lower q d hd ηpos ηsmall h hh
  exact ⟨M,mp,hM⟩

end
end AlmostNets
