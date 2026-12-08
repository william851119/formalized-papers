import KKEntropy.RainbowTriangles
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KKEntropy.Rainbow
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_degree (C : Coloring V) (c : Fin 3) :
    ∑ x,(neighbors C c x).card=2*(edges C c).card := by
  let E := edges C c
  have neighbor (x : V) : (neighbors C c x).image (fun y => ({x,y}:Finset V))=E.filter (x∈·) := by
    ext e
    constructor
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      have ⟨yx,col⟩ := (mem_neighbors ..).mp hy
      exact mem_filter.mpr ⟨(mem_edges ..).mpr ⟨by simp [yx.symm],col⟩,mem_insert_self ..⟩
    · intro he
      have ⟨he,hx⟩ := mem_filter.mp he
      have ⟨card,col⟩ := (mem_edges ..).mp he
      obtain ⟨y,hy⟩ := card_pos.mp (show 0<(e.erase x).card by rw [card_erase_of_mem hx,card]; decide)
      have ⟨yx,ye⟩ := mem_erase.mp hy
      have eq : ({x,y}:Finset V)=e := eq_of_subset_of_card_le
        (insert_subset hx (singleton_subset_iff.mpr ye)) (by simp [yx.symm,card])
      exact mem_image.mpr ⟨y,(mem_neighbors ..).mpr ⟨yx,eq ▸ col⟩,eq⟩
  have ic (x : V) : (neighbors C c x).card=(E.filter (x∈·)).card := by
    rw [←neighbor]
    symm
    apply card_image_iff.mpr
    intro a ha b hb eq
    change ({x,a}:Finset V)={x,b} at eq
    have h : a∈({x,b}:Finset V) := eq ▸ mem_insert_of_mem (mem_singleton_self a)
    exact ((mem_insert.mp h).resolve_left ((mem_neighbors ..).mp ha).1) |> mem_singleton.mp
  simp_rw [ic,card_filter]
  rw [sum_comm]
  have per (e : Finset V) (he : e∈E) : (∑ x : V,if x∈e then 1 else 0 : ℕ)=2 := by
    simp [(mem_edges .. |>.mp he).1]
  rw [sum_congr rfl per]
  simp [E,Nat.mul_comm]

/-- Opposite pairs in the seed K4 have the same color. -/
def baseColor (e : Finset (Fin 4)) : Option (Fin 3) :=
  if e∈({{0,1},{2,3}}:Finset (Finset (Fin 4))) then some 0 else
  if e∈({{0,2},{1,3}}:Finset (Finset (Fin 4))) then some 1 else
  if e∈({{0,3},{1,2}}:Finset (Finset (Fin 4))) then some 2 else none

def partner (c : Fin 3) (i : Fin 4) : Fin 4 := ![![1,0,3,2],![2,3,0,1],![3,2,1,0]] c i

def blowup (n : ℕ) : Coloring (Fin 4 × Fin n) := fun S => baseColor (S.image Prod.fst)

private theorem base_spec : ∀ c i j, baseColor {i,j}=some c ↔ j=partner c i := by decide +kernel
private theorem partner_ne : ∀ c i, partner c i≠i := by decide +kernel
private theorem closing : ∀ i, baseColor {partner 1 i,partner 2 i}=some 0 := by decide +kernel

theorem blowup_neighbors (n : ℕ) (c : Fin 3) (v : Fin 4 × Fin n) :
    neighbors (blowup n) c v=univ.image (fun k : Fin n => (partner c v.1,k)) := by
  ext w
  rw [mem_neighbors]
  have col : blowup n {v,w}=some c ↔ w.1=partner c v.1 := by
    simpa [blowup] using base_spec c v.1 w.1
  rw [col]
  constructor
  · rintro ⟨_,eq⟩
    exact mem_image.mpr ⟨w.2,mem_univ _,Prod.ext eq.symm rfl⟩
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact ⟨fun eq => partner_ne c v.1 (congrArg Prod.fst eq),rfl⟩

theorem blowup_degree (n : ℕ) (c : Fin 3) (v : Fin 4 × Fin n) : (neighbors (blowup n) c v).card=n := by
  rw [blowup_neighbors,card_image_of_injective _ fun _ _ h => congrArg Prod.snd h]
  simp

/-- Figure 1. The equal-part blowup has 2n² edges of each color and 4n³ rainbow triangles. -/
theorem figure1 (n : ℕ) :
    (∀ c,(edges (blowup n) c).card=2*n^2) ∧ (triangles (blowup n)).card=4*n^3 := by
  constructor
  · intro c
    have deg := sum_degree (blowup n) c
    simp only [blowup_degree,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at deg
    nlinarith
  · have full (v : Fin 4 × Fin n) : redCross (blowup n) v=cross (blowup n) v := by
      apply filter_true_of_mem
      intro p hp
      have ⟨g,b⟩ := mem_product.mp hp
      rw [blowup_neighbors] at g b
      obtain ⟨i,_,e⟩ := mem_image.mp g
      obtain ⟨j,_,f⟩ := mem_image.mp b
      simp only [blowup,image_insert,image_singleton,←e,←f]
      exact closing v.1
    rw [triangle_count]
    simp only [rooted_eq_cross,full,cross,card_product,blowup_degree,sum_const,card_univ,
      Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    change (4*n)*(n*n)=4*n^3
    ring

end
end KKEntropy.Rainbow
