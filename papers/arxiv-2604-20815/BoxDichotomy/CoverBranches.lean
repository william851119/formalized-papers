import BoxDichotomy.CoverCertificate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def boundaryPieces (e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ) {p q : ℕ} (hq : 0<q) (j : ℕ) :
    Finset (Tile X Y) :=
  let V := boundary a b p j
  let C := (chunks V q hq).choose
  let P := univ.filter (fun x=>(e x).val/p=j)
  C.image fun T=>(P,T.map (Function.Embedding.subtype _))

theorem boundary_good (e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ) {p q : ℕ} (hp : 0<p) (hq : 0<q)
    (j : ℕ) {T : Tile X Y} (hit : T∈boundaryPieces e a b (p:=p) hq j) : short p q T := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hit
  exact ⟨bin_width e hp j,by simpa using (chunks (boundary a b p j) q hq).choose_spec.2.1 _ hS⟩

theorem boundary_covers (e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ) {p q : ℕ} (hq : 0<q) (x : X) (y : Y)
    (hy : y∈boundary a b p ((e x).val/p)) :
    ∃T∈boundaryPieces e a b (p:=p) hq ((e x).val/p), x∈T.1 ∧ y∈T.2 := by
  let j := (e x).val/p
  let V := boundary a b p j
  obtain ⟨S,hS,hit⟩ := (chunks V q hq).choose_spec.2.2 ⟨y,hy⟩
  exact ⟨_,mem_image.mpr ⟨S,hS,rfl⟩, mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_map.mpr ⟨⟨y,hy⟩,hit,rfl⟩⟩

theorem boundary_cost (e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ) (p q : ℕ) (hq : 0<q) (H : ℕ) :
    (∑j : Fin (2^H),(boundaryPieces e a b (p:=p) hq j.val).card)*p*q ≤
      2^H*p*q+2*Fintype.card Y*p := by
  have per (j : Fin (2^H)) : (boundaryPieces e a b (p:=p) hq j.val).card*q ≤
      (boundary a b p j.val).card+q := by
    let V := boundary a b p j.val
    have card : (boundaryPieces e a b (p:=p) hq j.val).card≤V.card/q+1 :=
      card_image_le.trans (by simpa only [Fintype.card_coe] using (chunks V q hq).choose_spec.1)
    exact (Nat.mul_le_mul_right _ card).trans (by rw [Nat.add_mul,one_mul]; gcongr; exact Nat.div_mul_le_self ..)
  have total := sum_le_sum (s:=univ) (fun j _=>per j)
  simp only [←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have weights := (total.trans (Nat.add_le_add_right (boundary_total a b p H) _))
  have hit := Nat.mul_le_mul_right p weights
  simpa only [Nat.cast_id,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using hit

/-- A complete dyadic block fixes the current coordinate. Boundary blocks need no remaining
coordinate tests, since every one of their induced parts already meets the width caps. -/
theorem branches (e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ) (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (R : X→Y→Prop) (H : ℕ) (hH : H=height (Fintype.card X) p)
    (C : ∀z : Nodes H, Certificate
      (fun x : pointNode e p z => fun y : intervalNode a b p z=>R x.val y.val) p q) :
    ∃D : Certificate (fun x y=> (a y≤(e x).val ∧ (e x).val<b y) ∧ R x y) p q,
      D.tiles.card*p*q ≤ (∑z,(C z).tiles.card)*p*q+2^H*p*q+2*Fintype.card Y*p := by
  subst H
  let H := height (Fintype.card X) p
  let U (z : Nodes H) := pointNode e p z
  let V (z : Nodes H) := intervalNode a b p z
  let fulls (z : Nodes H) := (C z).tiles.map (liftTile (U z) (V z))
  let bounds (j : Fin (2^H)) := boundaryPieces e a b (p:=p) hq j.val
  let all := univ.biUnion fulls ∪ univ.biUnion bounds
  have good {T : Tile X Y} (hit : T∈all) :
      complete (fun x y=> (a y≤(e x).val ∧ (e x).val<b y) ∧ R x y) T ∨ short p q T := by
    rcases mem_union.mp hit with hf|hb
    · obtain ⟨z,_,hz⟩ := mem_biUnion.mp hf
      obtain ⟨K,hK,rfl⟩ := mem_map.mp hz
      rcases (C z).good K hK with whole|small
      · left
        intro x hx y hy
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
        exact ⟨node_complete e a b hp z i.prop j.prop,whole _ hi _ hj⟩
      · right
        simpa only [short,liftTile,Function.Embedding.coeFn_mk,card_map] using small
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      exact Or.inr (boundary_good e a b hp hq j.val hj)
  have cover (x : X) (y : Y) (hit : (a y≤(e x).val ∧ (e x).val<b y) ∧ R x y) :
      ∃T∈all, x∈T.1 ∧ y∈T.2 := by
    rcases node_or_boundary e a b hp x y hit.1 with ⟨z,hx,hy⟩|byBin
    · obtain ⟨K,hK,ix,iy⟩ := (C z).covers ⟨x,hx⟩ ⟨y,hy⟩ hit.2
      exact ⟨_,mem_union_left _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_map.mpr ⟨K,hK,rfl⟩⟩),
        mem_map.mpr ⟨⟨x,hx⟩,ix,rfl⟩,mem_map.mpr ⟨⟨y,hy⟩,iy,rfl⟩⟩
    · let j : Fin (2^H) := ⟨(e x).val/p,(Nat.div_le_div_right (e x).isLt.le).trans_lt (bin_lt ..)⟩
      obtain ⟨T,hT,ix,iy⟩ := boundary_covers e a b hq x y byBin
      exact ⟨T,mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hT⟩),ix,iy⟩
  refine ⟨⟨all,fun _=>good,cover⟩,?_⟩
  have count : all.card ≤ (∑ z,(C z).tiles.card)+∑ j,(bounds j).card := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add _ (card_biUnion_le ..)
    simpa only [fulls,card_map] using (card_biUnion_le (s:=univ) (t:=fulls))
  have combined := Nat.mul_le_mul_right q (Nat.mul_le_mul_right p count)
  have boundaryBound := boundary_cost e a b p q hq H
  change all.card*p*q≤(∑z,(C z).tiles.card)*p*q+2^H*p*q+2*Fintype.card Y*p
  rw [Nat.add_mul,Nat.add_mul] at combined
  dsimp only [bounds] at combined
  omega

end
end BoxDichotomy.Cover
