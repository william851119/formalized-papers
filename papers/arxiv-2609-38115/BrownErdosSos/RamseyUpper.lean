import BrownErdosSos.RamseyPairedColors

namespace BrownErdosSos.Ramsey
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r k n : ℕ}

omit [Fintype V] in
theorem Free.inside {H : Graph V} {p : ℕ} (f : BrownErdosSos.Free H p k)
    (W : Finset V) (size : W.card=p) : (H.filter (·⊆W)).card<k := by
  classical
  by_contra! many
  obtain ⟨A,sub,count⟩ := exists_subset_card_eq many
  have lower := f A (sub.trans (filter_subset ..)) count
  have inc : vertices A⊆W := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_vertices.mp hx
    exact (mem_filter.mp (sub he)).2 xe
  exact lower.not_ge ((card_le_card inc).trans size.le)

theorem coloring_of_graph (hr : 2≤r) (hk : 0<k) {H : Graph V} (un : Uniform H (2*r))
    (h : StrictFree H r r k) :
    ∃χ : Finset V→ℕ,Valid r (parameter r k) (quota r k) χ ∧
        colors r χ+H.card=(Fintype.card V).choose r := by
  classical
  have un' : Uniform H (r+r) := by rwa [←two_mul]
  obtain ⟨Q⟩ := distinct_splits hr hk un' h
  let χ (x : Finset V) := code V (Q.relabel x)
  have card (T : Graph V) : (T.image χ).card=(T.image Q.relabel).card := by
    change (T.image (code V ∘ Q.relabel)).card=_
    rw [←image_image,card_image_of_injective _ (code_injective V)]
  refine ⟨χ,?_,?_⟩
  · intro W wc
    apply (quota_iff wc χ).mpr
    have full := Q.palette (W.powersetCard r)
    rw [Q.full_card] at full
    have p : r*k+r=parameter r k := by simp [parameter,Nat.mul_add]
    have free : BrownErdosSos.Free H (parameter r k) k := p ▸ h.1
    have few := Free.inside free W wc
    have count : repetitions (W.powersetCard r) χ = (W.powersetCard r).card-((W.powersetCard r).image χ).card := by
      unfold repetitions
      congr!
    rw [count,card]
    omega
  · have all : H.filter (·⊆(univ:Finset V))=H := by ext; simp
    have eq := Q.palette ((univ:Finset V).powersetCard r)
    rw [Q.full_card,all] at eq
    unfold colors
    rw [card]
    exact eq.trans (sets_card V r)

theorem ES_add_xi_le (hr : 2≤r) (hk : 0<k) (n : ℕ) :
    ES r n (parameter r k) (quota r k)+xi (2*r) r k n≤n.choose r := by
  let e := ES r n (parameter r k) (quota r k)
  have colorable (H : Graph (Fin n)) (un : Uniform H (2*r)) (strict : StrictFree H (2*r-r) r k) :
      e+H.card≤n.choose r := by
    have eq : 2*r-r=r := by omega
    rw [eq] at strict
    obtain ⟨χ,valid,hc⟩ := coloring_of_graph hr hk un strict
    rw [Fintype.card_fin] at hc
    have b : e≤colors r χ := ES_le valid
    omega
  have bound : xi (2*r) r k n≤n.choose r-e :=
    maximum_le (fun H u s=>by have h := colorable H u s; omega)
  have eh : e≤n.choose r := by
    have ve : Valid r (parameter r k) (quota r k) (code (Fin n)) := by
      intro W wc
      rw [card_image_of_injective _ (code_injective _),card_powersetCard,wc]
      exact Nat.sub_le ..
    have ub : e≤colors r (code (Fin n)) := ES_le ve
    simpa [colors,card_image_of_injective _ (code_injective _),sets_card] using ub
  change e+_≤_
  omega

theorem lemma4_1 (hr : 2≤r) (hk : 2≤k) (n : ℕ) :
    ES r n (parameter r k) (quota r k)≤n.choose r-xi (2*r) r k n := by
  have h := ES_add_xi_le hr (by omega : 0<k) n
  omega

end
end BrownErdosSos.Ramsey
