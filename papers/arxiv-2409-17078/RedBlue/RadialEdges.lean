import RedBlue.RadialOrder
import RedBlue.Basic

namespace RedBlue
open ConvexHoles Finset Set
open scoped Classical
noncomputable section

namespace RadialPath
variable {S : Finset Point} {c : Point} (P : RadialPath S c)

def point (i : ℕ) : Point := if h : i<(S.erase c).card then P.ray ⟨i,h⟩ else c

theorem point_in {i : ℕ} (h : i<(S.erase c).card) : P.point i∈S.erase c := by
  rw [point,dif_pos h]
  exact (P.ray ⟨i,h⟩).2

theorem point_injective {i j : ℕ} (hi : i<(S.erase c).card) (hj : j<(S.erase c).card)
    (eq : P.point i=P.point j) : i=j := by
  rw [point,dif_pos hi,point,dif_pos hj] at eq
  exact congrArg Fin.val (P.ray.injective (Subtype.ext eq))

theorem point_surjective {x : Point} (hx : x∈S.erase c) :
    ∃ i∈range (S.erase c).card, P.point i=x := by
  obtain ⟨i,hi⟩ := P.ray.surjective ⟨x,hx⟩
  exact ⟨i.val,mem_range.mpr i.isLt,by simpa [point,i.isLt] using congrArg Subtype.val hi⟩

theorem successor_injective {i j : ℕ} (hi : i<(S.erase c).card) (hj : j<(S.erase c).card)
    (eq : P.point (i+1)=P.point (j+1)) : i=j := by
  by_cases a : i+1<(S.erase c).card <;> by_cases b : j+1<(S.erase c).card
  · have := P.point_injective a b eq
    omega
  · exact ((mem_erase.mp (P.point_in a)).1 (eq.trans (dif_neg b))).elim
  · exact ((mem_erase.mp (P.point_in b)).1 (eq.symm.trans (dif_neg a))).elim
  · omega

def edge (i : ℕ) : Finset Point := {c,P.point i,P.point (i+1)}

theorem edge_injective {i j : ℕ} (hi : i+1<(S.erase c).card) (hj : j+1<(S.erase c).card)
    (eq : P.edge i=P.edge j) : i=j := by
  have left {i j : ℕ} (a : i+1<(S.erase c).card) (b : j+1<(S.erase c).card)
      (e : P.edge i=P.edge j) : j ≤ i := by
    have ia : i<(S.erase c).card := by omega
    have jb : j<(S.erase c).card := by omega
    have h : P.point i∈P.edge j := e ▸ (by simp [edge])
    simp only [edge, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with pivot|same|next
    · exact ((mem_erase.mp (P.point_in ia)).1 pivot).elim
    · exact (P.point_injective ia jb same).ge
    · have := P.point_injective ia b next
      omega
  exact le_antisymm (left hj hi eq.symm) (left hi hj eq)

theorem edge_clean {i : ℕ} (hi : i+1<(S.erase c).card) : CleanIn S (P.edge i) := by
  have h : i<(S.erase c).card := by omega
  have clean := P.clean ⟨i,h⟩ ⟨i+1,hi⟩ rfl
  intro z hz inside
  simp only [edge,point,dif_pos h,dif_pos hi,coe_insert,coe_singleton] at inside ⊢
  exact clean z hz inside

end RadialPath

theorem triangle_of_colors {R B : Finset Point} {C : Set Point} {b x y : Point}
    (dis : Disjoint R B) (bb : b∈B) (xr : x∈R) (yr : y∈R) (xy : x≠y)
    (inC : ({b,x,y} : Set Point) ⊆ C) (clean : CleanIn (R∪B) {b,x,y}) :
    {b,x,y} ∈ triangles R B C := by
  have br : b∉R := fun h => Finset.disjoint_left.mp dis h bb
  have xb : x∉B := Finset.disjoint_left.mp dis xr
  have yb : y∉B := Finset.disjoint_left.mp dis yr
  have bx : b≠x := fun e => br (e ▸ xr)
  have by_ : b≠y := fun e => br (e ▸ yr)
  refine mem_triangles.mpr ⟨⟨?_,?_⟩,by simpa using inC,?_,?_,clean⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact mem_union_right _ bb
    · rcases mem_insert.mp h with rfl|h
      · exact mem_union_left _ xr
      · exact mem_union_left _ (mem_singleton.mp h ▸ yr)
  · simp [bx,by_,xy]
  · rw [Finset.insert_inter_of_notMem br,Finset.insert_inter_of_mem xr,Finset.singleton_inter_of_mem yr]
    simp [xy]
  · rw [Finset.insert_inter_of_mem bb,Finset.insert_inter_of_notMem xb,Finset.singleton_inter_of_notMem yb]
    simp

end
end RedBlue
