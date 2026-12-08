import ColorfulKK.CompleteParts
import ColorfulKK.ExactCells

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)
variable (ne : Nonempty (Ω G)) {hr : 3≤r} (H : Extremal G) (E : ExactProperties G (Ordered.law ne) hr)

abbrev Part := ↥(parts G)
def representative (s : Part G) := (parts_inhabited G s.prop).choose
theorem representative_mem (s : Part G) : representative G s∈s.val := (parts_inhabited G s.prop).choose_spec

def quotientGraph : Graph (Part G) r where
  color B D := G.color (representative G B) (representative G D)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

include H E in
theorem quotient_color (B D : Part G) {x y : V} (hx : x∈B.val) (hy : y∈D.val) :
    (quotientGraph G).color B D=G.color x y :=
  biclique G ne H E B.prop D.prop hx (representative_mem G B) hy (representative_mem G D)

include H E in
theorem quotient_complete : (quotientGraph G).Complete := by
  intro B D diff
  exact (G.mem_directed_iff ..).mp (cross_present G ne H E B.prop D.prop (fun eq=>diff (Subtype.ext eq))
    (representative_mem G B) (representative_mem G D))

private theorem rainbow_colors {W : Type*} {k : ℕ} (A : Graph W k) (x y z : W) :
    A.Rainbow x y z ↔ (A.color x y).isSome=true ∧ (A.color x z).isSome=true ∧ (A.color y z).isSome=true ∧
      A.color x y≠A.color x z ∧ A.color x y≠A.color y z ∧ A.color x z≠A.color y z := by
  constructor
  · exact fun h=>h.2.2.2
  · intro h
    have diff (u v : W) (c : (A.color u v).isSome=true) : u≠v := by rintro rfl; simp [A.loopless] at c
    exact ⟨diff _ _ h.1,diff _ _ h.2.1,diff _ _ h.2.2.1,h⟩

include H E in
theorem quotient_rainbow (B D C : Part G) {x y z : V} (hx : x∈B.val) (hy : y∈D.val) (hz : z∈C.val) :
    (quotientGraph G).Rainbow B D C ↔ G.Rainbow x y z := by
  rw [rainbow_colors,rainbow_colors,quotient_color G ne H E B D hx hy,quotient_color G ne H E B C hx hz,quotient_color G ne H E D C hy hz]

variable (Z : slack G (Ordered.law ne)=0)

def cellEquiv (hr : 3≤r) (a : Ω G) : SplitCell G a ≃ Part G :=
  Equiv.ofBijective (fun j=>⟨splitFiber G j.1 a j.2,split_part G ne Z (hr:=hr) a j⟩) (by
    constructor
    · exact fun _ _ e=>split_injective G ne Z (hr:=hr) a (congrArg Subtype.val e)
    · rintro ⟨s,mem⟩
      rw [←split_family G ne Z (hr:=hr) a] at mem
      obtain ⟨j,_,eq⟩ := mem_image.mp mem
      exact ⟨j,Subtype.ext eq⟩)

theorem cellEquiv_val (a : Ω G) (j : SplitCell G a) :
    (cellEquiv G ne Z hr a j).val=splitFiber G j.1 a j.2 := rfl

theorem cell_counts (i : Fin 3) (a : Ω G) :
    (univ.filter (fun s : Part G => ((cellEquiv G ne Z hr a).symm s).1=i)).card=(marks G i a).card := by
  let e := cellEquiv G ne Z hr a
  let f : ↥(marks G i a) → Part G := fun c=>e ⟨i,c⟩
  have inj : Function.Injective f := by intro c d eq; exact eq_of_heq (Sigma.mk.inj (e.injective eq)).2
  have setEq : univ.filter (fun s : Part G=>(e.symm s).1=i)=univ.image f := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro eq
      generalize hj : e.symm s=p at eq
      obtain ⟨j,c⟩ := p
      dsimp at eq
      subst j
      exact ⟨c,(congrArg e hj).symm.trans (e.apply_symm_apply s)⟩
    · rintro ⟨c,rfl⟩; dsimp only [f]; rw [e.symm_apply_apply]
  change (univ.filter (fun s : Part G=>(e.symm s).1=i)).card=_
  rw [setEq,card_image_of_injective _ inj,card_univ,Fintype.card_coe]

end
end ColorfulKK.Triangle
