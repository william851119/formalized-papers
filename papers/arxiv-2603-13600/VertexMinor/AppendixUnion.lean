import VertexMinor.SubdivisionToggle
import EvenDegeneracy.Random.Events
import Mathlib.Data.Finset.Powerset

namespace VertexMinor
open Finset SimpleGraph CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {n k : ℕ}

private abbrev layer (n r : ℕ) := (univ : Finset (Fin n)).powersetCard r

/-- Exposing a larger forbidden set suffices for any smaller one containing the roots. -/
theorem ExtendsPath.restrict {V : Type*} [LinearOrder V] {G : SimpleGraph V} {F D : Finset V}
    {e : V×V} {a b : V} (h : ExtendsPath G D e a b) (sub : F⊆D) : ExtendsPath G F e a b :=
  ⟨fun m=>h.first_fresh (sub m),fun m=>h.second_fresh (sub m),h.link,
    fun x hx=>h.first_neighbors x (sub hx),fun x hx=>h.second_neighbors x (sub hx)⟩

/-- A union bound over a set of exactly k² vertices and two specified roots. -/
theorem missing_paths_union (P : Law (SimpleGraph (Fin n))) (fit : k^2≤n) {ε : ℝ} (nonneg : 0≤ε)
    (fixed : ∀F : Finset (Fin n), F.card=k^2 → ∀u v : F, u≠v →
      prob P (fun G=>¬∃a b,ExtendsPath G F (u.val,v.val) a b)≤ε) :
    prob P (fun G=>¬Good G k)≤(n:ℝ)^(k^2+2)*ε := by
  let index := ↥(layer n (k^2)) × Fin n × Fin n
  let E (j : index) (G : SimpleGraph (Fin n)) := j.2.1∈j.1.val ∧ j.2.2∈j.1.val ∧ j.2.1≠j.2.2 ∧
    ¬∃a b, ExtendsPath G j.1.val (j.2.1,j.2.2) a b
  have dominates (G : SimpleGraph (Fin n)) (h : ¬Good G k) : ∃ j,E j G := by
    unfold Good at h
    push Not at h
    obtain ⟨S,F,_,sub,small,e,ep,fail⟩ := h
    obtain ⟨D,fd,_,size⟩ := exists_subsuperset_card_eq (subset_univ F) small (by simpa using fit)
    have p := mem_rootPairs.mp ep
    refine ⟨(⟨D,mem_powersetCard.mpr ⟨subset_univ _,size⟩⟩,e.1,e.2),fd (sub p.1),fd (sub p.2.1),p.2.2.ne,?_⟩
    rintro ⟨a,b,ext⟩
    exact fail a b (ext.restrict fd)
  have each (j : index) : prob P (E j)≤ε := by
    by_cases ok : j.2.1∈j.1.val ∧ j.2.2∈j.1.val ∧ j.2.1≠j.2.2
    · exact (prob_mono P _ _ (fun _ h=>h.2.2.2)).trans
        (fixed j.1.val (mem_powersetCard.mp j.1.prop).2 ⟨_,ok.1⟩ ⟨_,ok.2.1⟩ (fun h=>ok.2.2 (congrArg Subtype.val h)))
    · have zero : ∀ G, ¬E j G := fun _ h=>ok ⟨h.1,h.2.1,h.2.2.1⟩
      simpa only [prob,if_neg (zero _),sum_const_zero] using nonneg
  have ub := ((prob_mono P _ _ dominates).trans (prob_union_le P E)).trans (sum_le_sum (fun i _=>each i))
  simp only [sum_const,card_univ,nsmul_eq_mul,index,Fintype.card_prod,Fintype.card_coe,layer,
    card_powersetCard,card_univ,Fintype.card_fin,Nat.cast_mul] at ub
  apply ub.trans
  apply mul_le_mul_of_nonneg_right _ nonneg
  rw [pow_add,show (n:ℝ)^2=n*n from sq _]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (k^2)) (by positivity)

/-- Union bound for the common-neighbor condition over all sets of a fixed size. -/
theorem missing_common_union (P : Law (SimpleGraph (Fin n))) (r : ℕ) {ε : ℝ} (nonneg : 0≤ε)
    (fixed : ∀F : Finset (Fin n), F.card=r → prob P (fun G=>¬∃z∉F,∀x∈F,G.Adj z x)≤ε) :
    prob P (fun G=>¬CommonNeighborSets G r)≤(n:ℝ)^r*ε := by
  let E (F : layer n r) (G : SimpleGraph (Fin n)) := ¬∃z∉F.val,∀x∈F.val,G.Adj z x
  have sub (G : SimpleGraph (Fin n)) (h : ¬CommonNeighborSets G r) : ∃j,E j G := by
    unfold CommonNeighborSets at h
    push Not at h
    obtain ⟨F,size,bad⟩ := h
    exact ⟨⟨F,mem_powersetCard.mpr ⟨subset_univ F,size⟩⟩,fun ⟨z,hz,adj⟩=>by
      obtain ⟨x,hx,missing⟩ := bad z hz
      exact missing (adj x hx)⟩
  have each (F : layer n r) := fixed F.val (mem_powersetCard.mp F.prop).2
  have ub := ((prob_mono P _ _ sub).trans (prob_union_le P E)).trans (sum_le_sum (fun i _=>each i))
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,layer,card_powersetCard,card_univ,
    Fintype.card_fin] at ub
  exact ub.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n r) nonneg)

end
end VertexMinor
