import ColorfulKK.PlaneSharpness
import ColorfulKK.ColorCounts

namespace ColorfulKK.Graph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

private theorem pair_mem_color {x y : V} {c : Fin r} (xy : G.color x y=some c) : {x,y}∈G.colorEdges c := by
  have ne : x≠y := by rintro rfl; simp [G.loopless] at xy
  have prop : G.Proper {x,y} := by
    refine ⟨?_,?_⟩
    · intro s hs t ht st
      simp only [mem_insert,mem_singleton] at hs ht
      have forward : (G.color x y).isSome=true := by simp [xy]
      have reverse : (G.color y x).isSome=true := (G.symm y x) ▸ forward
      grind
    · intro a ha b hb z hz ab az bz
      simp only [mem_insert,mem_singleton] at ha hb hz
      grind
  exact mem_filter.mpr ⟨G.mem_cliques.mpr ⟨card_pair ne,prop⟩,x,mem_insert_self ..,y,by simp,xy⟩

private theorem ordered_edge_color {c : Fin r} {S : Finset V} (hS : S∈G.colorEdges c)
    {x y : V} (hx : x∈S) (hy : y∈S) (ne : x≠y) : G.color x y=some c := by
  obtain ⟨cl,u,hu,v,hv,col⟩ := mem_filter.mp hS
  have eq : {x,y}=S := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [(G.mem_cliques.mp cl).1,card_pair ne])
  rw [←eq] at hu hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact col | exact (G.symm ..).trans col | simp [G.loopless] at col

private def edgeColorEquiv (c : Fin r) :
    (Σ S : ↥(G.colorEdges c),↥S.val.offDiag) ≃ (Σ x : V,↥(G.neighbors x c)) where
  toFun p := ⟨p.2.val.1,⟨p.2.val.2,mem_filter.mpr ⟨mem_univ _,G.ordered_edge_color p.1.prop
    (mem_offDiag.mp p.2.prop).1 (mem_offDiag.mp p.2.prop).2.1 (mem_offDiag.mp p.2.prop).2.2⟩⟩⟩
  invFun p := ⟨⟨{p.1,p.2.val},G.pair_mem_color (mem_filter.mp p.2.prop).2⟩,
    ⟨(p.1,p.2.val),mem_offDiag.mpr ⟨mem_insert_self ..,by simp,by
      have h := (mem_filter.mp p.2.prop).2
      intro eq; change p.1=p.2.val at eq; rw [←eq,G.loopless] at h; contradiction⟩⟩⟩
  right_inv _ := rfl
  left_inv := by
    rintro ⟨⟨S,hS⟩,⟨⟨x,y⟩,hp⟩⟩
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hp
    have eq : {x,y}=S := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [(G.mem_cliques.mp (mem_filter.mp hS).1).1,card_pair ne])
    subst S
    rfl

theorem degree_color_count (c : Fin r) :
    2*(G.colorEdges c).card=∑x,(G.neighbors x c).card := by
  have eq := Fintype.card_congr (G.edgeColorEquiv c)
  simp only [Fintype.card_sigma,Fintype.card_coe] at eq
  have card (s : ↥(G.colorEdges c)) : s.val.offDiag.card=2 := by
    rw [offDiag_card,(G.mem_cliques.mp (mem_filter.mp s.prop).1).1]
  simpa only [card,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id,
    Nat.mul_comm (G.colorEdges c).card 2] using eq

omit [DecidableEq V] in
theorem blowup_color_degree (b : ℕ) (c : Fin r) (x : V×Fin b) :
    ((Clique.blowup G b).neighbors x c).card=(G.neighbors x.1 c).card*b := by
  have eq : (Clique.blowup G b).neighbors x c=G.neighbors x.1 c ×ˢ (univ : Finset (Fin b)) := by
    ext y; simp [neighbors,Clique.blowup]
  simp [eq]

theorem PlaneColoring.blowup_color_count {G : Graph V r} (h : G.PlaneColoring) (b : ℕ) (c : Fin r) :
    2*((Clique.blowup G b).colorEdges c).card=(r-1)^2*(r-2)*b^2 := by
  have degree (x : V) : (G.neighbors x c).card=r-2 := by
    obtain ⟨y,hy⟩ := G.every_color h.lineModel.planeCounts x c
    exact h.lineModel.planeCounts.degree x y c (mem_filter.mp hy).2
  rw [degree_color_count]
  simp only [blowup_color_degree,degree,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,h.points]
  ring

end
end ColorfulKK.Graph

namespace ColorfulKK
open Finset
open scoped Classical
noncomputable section

/-- The K₄ with its three matching colors and every balanced blowup attain
the three-color product bound. -/
theorem three_color_sharp (b : ℕ) :
    let G := Clique.blowup (FieldPlane.graph (ZMod 2)) b
    (∀c,(G.colorEdges c).card=2*b^2) ∧ (G.cliques 3).card=4*b^3 := by
  have h := FieldPlane.planeColoring (ZMod 2)
  have T := h.edge_triangle_counts.2
  dsimp only
  refine ⟨fun c=>?_,?_⟩
  · have count := h.blowup_color_count b c
    conv at count => rhs; rw [ZMod.card]; norm_num
    omega
  · conv at T => rhs; rw [ZMod.card]; norm_num
    rw [Clique.blowup_count,show ((FieldPlane.graph (ZMod 2)).cliques 3).card=4 by omega]

end
end ColorfulKK
