import ColorfulKK.Quotient
import ColorfulKK.ClassMixture

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def drawPart (B : Part G) := uniform B.val (parts_inhabited G B.prop)
def drawPair (L : Law (Part G×Part G)) :=
  mixture L (fun p=>joint (drawPart G p.1) (fun _=>drawPart G p.2))

def diagonal := (univ : Finset (Part G)).image (fun B=>(B,B))
theorem diagonal_card : (diagonal G).card=(parts G).card := by
  rw [diagonal,card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h),card_univ,Fintype.card_coe]
theorem mem_diagonal (B D : Part G) : (B,D)∈diagonal G ↔ B=D := by simp [diagonal]

variable (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr)

include ne in
theorem diagonal_live : (diagonal G).Nonempty :=
  ⟨_,mem_image_of_mem _ (mem_univ (⟨_,mem_image_of_mem (fiber G 0) (mem_univ ne.some)⟩ : Part G))⟩

include E in
theorem offdiag_live : (univ : Finset (Part G)).offDiag.Nonempty := by
  apply card_pos.mp
  rw [offDiag_card,card_univ,Fintype.card_coe,parts_card G ne E]
  have many : 4≤(r-1)^2 := Nat.pow_le_pow_left (show 2≤r-1 by omega) 2
  exact Nat.sub_pos_of_lt (by nlinarith)

include E in
theorem draw_mass (L : Law (Part G×Part G)) (B D : Part G) {x y : V} (hx : x∈B.val) (hy : y∈D.val) :
    (drawPair G L).mass (x,y)=L.mass (B,D)*(B.val.card:ℝ)⁻¹*(D.val.card:ℝ)⁻¹ := by
  have apart {B C : Part G} (diff : B≠C) {x : V} (mem : x∈B.val) : x∉C.val :=
    fun h=>disjoint_left.mp (parts_disjoint G ne E B.prop C.prop (fun e=>diff (Subtype.ext e))) mem h
  rw [drawPair,mixture_mass,sum_eq_single (B,D)]
  · simp only [joint,drawPart,uniform_mass,if_pos hx,if_pos hy]; ring
  · rintro ⟨B',D'⟩ _ diff
    by_cases b : B=B'
    · subst B'; have d : D≠D' := fun e=>diff (Prod.ext rfl e.symm)
      simp [joint,drawPart,uniform_mass,apart d hy]
    · simp [joint,drawPart,uniform_mass,apart b hx]
  · simp

theorem draw_support (L : Law (Part G×Part G)) {x y : V} (pos : 0<(drawPair G L).mass (x,y)) :
    x∈(parts G).biUnion id ∧ y∈(parts G).biUnion id := by
  rw [drawPair,mixture_mass] at pos
  have live : ∃j : Part G×Part G,0<L.mass j*(joint (drawPart G j.1) (fun _=>drawPart G j.2)).mass (x,y) := by
    by_contra! no
    exact (not_lt_of_ge (sum_nonpos (fun j _=>no j))) pos
  obtain ⟨⟨B,D⟩,p⟩ := live
  have px : x∈B.val := by by_contra h; simp [joint,drawPart,uniform_mass,h] at p
  have py : y∈D.val := by by_contra h; simp [joint,drawPart,uniform_mass,h] at p
  exact ⟨mem_biUnion.mpr ⟨_,B.prop,px⟩,mem_biUnion.mpr ⟨_,D.prop,py⟩⟩

theorem apex_supported (a : Ω G) : G.vertex 0 a∈(parts G).biUnion id :=
  mem_biUnion.mpr ⟨_,mem_image_of_mem (fiber G 0) (mem_univ a),apex_in_fiber G a⟩

def firstPair (ne : Nonempty (Ω G)) :=
  push (extension G (Ordered.law ne) 0) (fun z : Ω G×V=>(G.vertex 0 z.1,z.2))

theorem first_supported {x y : V} (pos : 0<(firstPair G ne).mass (x,y)) :
    x∈(parts G).biUnion id ∧ y∈(parts G).biUnion id := by
  obtain ⟨⟨a,v⟩,eq,p⟩ := (push_mass_pos_iff ..).mp pos
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨apex_supported G a,mem_biUnion.mpr ⟨_,mem_image_of_mem (fiber G 0) (mem_univ a),
    (mem_fiber ..).mpr (extension_candidate G (Ordered.law ne) 0 a v p)⟩⟩

theorem edge_supported {x y : V} (pos : 0<(push (Ordered.law ne) (G.pair 0 1)).mass (x,y)) :
    x∈(parts G).biUnion id ∧ y∈(parts G).biUnion id := by
  obtain ⟨a,eq,_⟩ := (push_mass_pos_iff ..).mp pos
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨apex_supported G a,?_⟩
  have eq : G.vertex 0 (focus G 1 a)=G.vertex 1 a :=
    (focus_vertex G 1 (focus G 1 a)).symm.trans (congrArg (G.vertex (d:=3) 1) (focus_twice G 1 a))
  exact eq ▸ apex_supported G (focus G 1 a)

theorem sampling_ext (L : Law (V×V)) (K : Law (Part G×Part G))
    (support : ∀ x y,0<L.mass (x,y) → x∈(parts G).biUnion id ∧ y∈(parts G).biUnion id)
    (values : ∀ (B D : Part G) x y, x∈B.val → y∈D.val → L.mass (x,y)=(drawPair G K).mass (x,y)) :
    L=drawPair G K := by
  apply Law.ext_mass
  rintro ⟨x,y⟩
  by_cases ok : x∈(parts G).biUnion id ∧ y∈(parts G).biUnion id
  · obtain ⟨B,b,hx⟩ := mem_biUnion.mp ok.1
    obtain ⟨D,d,hy⟩ := mem_biUnion.mp ok.2
    exact values ⟨B,b⟩ ⟨D,d⟩ x y hx hy
  · have p := le_of_not_gt (fun h=>ok (support x y h))
    have q := le_of_not_gt (fun h=>ok (draw_support G K h))
    exact (le_antisymm p (L.nonneg _)).trans (le_antisymm q ((drawPair G K).nonneg _)).symm

end
end ColorfulKK.Triangle
