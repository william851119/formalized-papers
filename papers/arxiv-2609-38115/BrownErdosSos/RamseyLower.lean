import BrownErdosSos.RamseyMultiplicity

namespace BrownErdosSos.Ramsey
open Finset
open scoped Classical
noncomputable section

/-- The simple graph obtained from any valid coloring certifies the finite lower bound. -/
theorem graph_of_coloring [Fintype V] {r k : ℕ} (hk : 2≤k) (room : parameter r k≤Fintype.card V)
    (χ : Finset V→ℕ) (valid : Valid r (parameter r k) (quota r k) χ) :
    ∃H : Graph V,Uniform H (2*r) ∧ Free H (parameter r k) k ∧
      (Fintype.card V).choose r≤colors r χ+H.card+(k-2) := by
  classical
  let S := sets V r
  obtain ⟨R,sub,all,inj⟩ := select_preimages S χ (J:=S.image χ) Subset.rfl
  have par : parameter r k=r*(k+1) := rfl
  have two : 2*r≤Fintype.card V := by
    have b := Nat.mul_le_mul_right r (show 2≤k+1 by omega)
    rw [Nat.mul_comm (k+1) r] at b
    omega
  have chooseSupport (x) (hx : x∈S\R) :
      ∃e : Finset V,e.card=2*r ∧ x⊆e ∧ ∃y∈R,y.card=r ∧ y⊆e ∧ χ y=χ x := by
    have xs := (mem_sdiff.mp hx).1
    obtain ⟨y,yr,yc⟩ := mem_image.mp (all ▸ mem_image_of_mem χ xs : χ x∈R.image χ)
    have xc := (mem_powersetCard.mp xs).2
    have rc := (mem_powersetCard.mp (sub yr)).2
    have b := card_union_le x y
    obtain ⟨e,inc,ec⟩ := extend_set (x∪y) (by omega : (x∪y).card≤2*r) two
    exact ⟨e,ec,subset_union_left.trans inc,y,yr,rc,subset_union_right.trans inc,yc⟩
  let F (x : Finset V) := if hx : x∈S\R then (chooseSupport x hx).choose else ∅
  have pad (x) (hx : x∈S\R) : (F x).card=2*r ∧ x⊆F x ∧ ∃y∈R,y.card=r ∧ y⊆F x ∧ χ y=χ x := by
    simpa only [F,dif_pos hx] using (chooseSupport x hx).choose_spec
  have good := claim4_3 (by omega) room χ valid R F (fun x hx=>(pad x hx).2)
  have loss := discard_bound hk (fun x hx=>(pad x hx).1) good
  refine ⟨(S\R).image F,?_,good.simple,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (pad x hx).1
  · have same := card_image_of_injOn inj
    rw [all] at same
    have sc : S.card=(Fintype.card V).choose r := sets_card ..
    change _≤(S.image χ).card+_+_
    rw [card_sdiff_of_subset sub] at loss
    omega

theorem lemma4_2 {r k n : ℕ} (hk : 2≤k) (room : parameter r k≤n) :
    n.choose r-f (2*r) n (parameter r k) k-(k-2)≤ES r n (parameter r k) (quota r k) := by
  obtain ⟨χ,valid,count⟩ := ES_attained (r:=r) (n:=n) (p:=parameter r k) (q:=quota r k)
    (Nat.sub_le ..)
  obtain ⟨H,un,ok,lim⟩ := graph_of_coloring hk (by simpa using room) χ valid
  have bound : H.card≤f (2*r) n (parameter r k) k := le_maximum H un ok
  simp only [Fintype.card_fin,count] at lim
  omega

end
end BrownErdosSos.Ramsey
