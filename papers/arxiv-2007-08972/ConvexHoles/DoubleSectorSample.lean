import ConvexHoles.DoubleWindowGeometry
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

def firstTwoTurns : List (ℕ×ℕ×ℕ) :=
  [(0,1,4),(0,4,2),(0,1,5),(0,5,2),(0,2,6),(0,6,3),(0,2,7),(0,7,3)]

structure DoubleSectorSample (A B : Finset (Space 2)) (c u m v : Space 2) where
  points : NamedPlane 9
  onto : Function.Surjective points.label
  sub : points.ambient⊆A∪B
  left : ∀i : Fin 9,i.val<4 → (points.label i).val∈A
  right : ∀i : Fin 9,4 ≤ i.val → (points.label i).val∈B
  sep : ∀a<4,∀b<9,4≤b → points.point a 0<points.point b 0
  apex : points.point 0=c
  first : points.point 1=u
  middle : points.point 2=m
  last : points.point 3=v
  known : ∀x∈A∪B,x∈planarWedge c u m ∪ planarWedge c m v → x∈points.ambient
  inside : ∀i : Fin 9,i.val<8 → (points.label i).val∈planarWedge c u m ∪ planarWedge c m v
  outside : points.point 8∉planarWedge c u m ∪ planarWedge c m v
  shape : ∀t∈firstTwoTurns,tripleSign (points.point t.1) (points.point t.2.1) (points.point t.2.2)=true

/-- Select the apex, three consecutive boundary points and their four right
occupants, and then choose a right point outside both wedges. -/
theorem two_sector_sample {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B : Finset _))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (many : 5≤B.card) {c u m v : Space 2}
    (ca : c∈A) (ua : u∈A) (ma : m∈A) (va : v∈A)
    (one : 0<planarOrientation c u m) (two : 0<planarOrientation c m v)
    (uv : u≠v)
    (clean₁ : ∀a∈A,a∈planarWedge c u m → a=c ∨ a=u ∨ a=m)
    (clean₂ : ∀a∈A,a∈planarWedge c m v → a=c ∨ a=m ∨ a=v)
    (two₁ : (B.filter (·∈planarWedge c u m)).card=2)
    (two₂ : (B.filter (·∈planarWedge c m v)).card=2) : Nonempty (DoubleSectorSample A B c u m v) := by
  let W := planarWedge c u m ∪ planarWedge c m v
  let W₁ := planarWedge c u m
  let W₂ := planarWedge c m v
  have split : W=W₁∪W₂ := rfl
  have apart {x y} (xa : x∈A) (yb : y∈B) : x≠y := fun e=>(sep _ xa _ yb).ne (congrArg (fun p : Space 2=>p 0) e)
  have c_ne_u : c≠u := by rintro rfl; simp [planarOrientation] at one
  have c_ne_m : c≠m := by rintro rfl; simp at one
  have c_ne_v : c≠v := by rintro rfl; simp at two
  have u_ne_m : u≠m := by rintro rfl; simp at one
  have m_ne_v : m≠v := by rintro rfl; simp at two
  have u_ne_v : u≠v := uv
  let B₁ := B.filter (·∈W₁)
  let B₂ := B.filter (·∈W₂)
  obtain ⟨a,b,ab,pair₁⟩ := Finset.card_eq_two.mp (show B₁.card=2 from two₁)
  obtain ⟨d,e,de,pair₂⟩ := Finset.card_eq_two.mp (show B₂.card=2 from two₂)
  have a₁ : a∈B₁ := pair₁ ▸ (by simp)
  have b₁ : b∈B₁ := pair₁ ▸ (by simp)
  have d₂ : d∈B₂ := pair₂ ▸ (by simp)
  have e₂ : e∈B₂ := pair₂ ▸ (by simp)
  have disj {x y} (h : x∈B₁) (k : y∈B₂) : x≠y := by
    rintro rfl
    have l := ((mem_wedge_iff_sides one).mp (mem_filter.mp h).2).2
    have r := ((mem_wedge_iff_sides two).mp (mem_filter.mp k).2).1
    have ne := orientation_nonzero gp (Finset.mem_union_left B ca) (Finset.mem_union_left B ma)
      (Finset.mem_union_right A (mem_filter.mp h).1) c_ne_m (apart ca (mem_filter.mp h).1) (apart ma (mem_filter.mp h).1)
    rw [orientation_swap c m x] at l
    exact ne (by linarith)
  obtain ⟨z,zb,zo⟩ : ∃z∈B,z∉W := by
    by_contra! all
    have sub : B⊆B₁∪B₂ := by
      intro x h
      have hx := all x h
      rw [split] at hx
      exact (Finset.mem_union).mpr (hx.imp (fun t=>mem_filter.mpr ⟨h,t⟩) (fun t=>mem_filter.mpr ⟨h,t⟩))
    have le := (Finset.card_le_card sub).trans (card_union_le B₁ B₂)
    change _ ≤ (B.filter (·∈planarWedge c u m)).card + (B.filter (·∈planarWedge c m v)).card at le
    omega
  have wide₁ {p} (h : p∈B₁) : p∈W := split ▸ Or.inl (mem_filter.mp h).2
  have wide₂ {p} (h : p∈B₂) : p∈W := split ▸ Or.inr (mem_filter.mp h).2
  have distinctZ {p} (h : p∈W) : p≠z := fun eq=>zo (eq ▸ h)
  let l := [c,u,m,v,a,b,d,e,z]
  let D := l.toFinset
  have nd : l.Nodup := by
    simp only [l,List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,and_true,not_or]
    repeat' constructor
    all_goals first | assumption | apply apart <;> first | assumption | exact (mem_filter.mp a₁).1 | exact (mem_filter.mp b₁).1 | exact (mem_filter.mp d₂).1 | exact (mem_filter.mp e₂).1
                    | apply disj <;> assumption
                    | apply distinctZ <;> first | exact wide₁ a₁ | exact wide₁ b₁ | exact wide₂ d₂ | exact wide₂ e₂
  let f : Fin 9 → Space 2 := l.get
  have fmem (i : Fin 9) : f i∈D := List.mem_toFinset.mpr (l.get_mem i)
  have inj : Function.Injective f := List.nodup_iff_injective_get.mp nd
  let emb : Fin 9 ↪ ↥D := ⟨fun i=>⟨f i,fmem i⟩,fun _ _ eq=>inj (congrArg Subtype.val eq)⟩
  have surj : Function.Surjective emb := by
    intro x
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp x.property)
    exact ⟨j,Subtype.ext hj⟩
  have left (i : Fin 9) (h : i.val<4) : f i∈A := by
    fin_cases i <;> first | exact ca | exact ua | exact ma | exact va | contradiction
  have right (i : Fin 9) (h : 4 ≤ i.val) : f i∈B := by
    fin_cases i <;> first | exact (mem_filter.mp a₁).1 | exact (mem_filter.mp b₁).1 |
      exact (mem_filter.mp d₂).1 | exact (mem_filter.mp e₂).1 | exact zb | contradiction
  have sub : D⊆A∪B := by
    intro x h
    obtain ⟨j,hj⟩ := surj ⟨x,h⟩
    have e' : f j=x := congrArg Subtype.val hj
    rw [←e']
    exact (lt_or_ge j.val 4).elim (fun q=>Finset.mem_union_left _ (left j q)) (fun q=>Finset.mem_union_right _ (right j q))
  let P : NamedPlane 9 := ⟨D,generalPosition_subset gp sub,emb,fun i j eq=>
    inj (xinj (sub (fmem i)) (sub (fmem j)) eq),fun _ _ _=>False⟩
  have pos {p q r} (h : 0<planarOrientation p q r) : tripleSign p q r=true := by simpa [tripleSign] using h
  have strict₁ {p} (hp : p∈B₁) : tripleSign c u p=true ∧ tripleSign c p m=true :=
    (mem_wedge_iff_signs gp (Finset.mem_union_left _ ca) (Finset.mem_union_left _ ua) (Finset.mem_union_left _ ma)
      (Finset.mem_union_right _ (mem_filter.mp hp).1) c_ne_u c_ne_m (apart ca (mem_filter.mp hp).1)
      (apart ua (mem_filter.mp hp).1) (apart ma (mem_filter.mp hp).1) (pos one)).mp (mem_filter.mp hp).2
  have strict₂ {p} (hp : p∈B₂) : tripleSign c m p=true ∧ tripleSign c p v=true :=
    (mem_wedge_iff_signs gp (Finset.mem_union_left _ ca) (Finset.mem_union_left _ ma) (Finset.mem_union_left _ va)
      (Finset.mem_union_right _ (mem_filter.mp hp).1) c_ne_m c_ne_v (apart ca (mem_filter.mp hp).1)
      (apart ma (mem_filter.mp hp).1) (apart va (mem_filter.mp hp).1) (pos two)).mp (mem_filter.mp hp).2
  refine ⟨⟨P,surj,sub,left,right,?_,rfl,rfl,rfl,rfl,?_,?_,zo,?_⟩⟩
  · intro i hi j hj low
    let i' : Fin 9 := ⟨i,by omega⟩
    let j' : Fin 9 := ⟨j,hj⟩
    exact (show P.point i'.val 0<P.point j'.val 0 by
      rw [P.point_val,P.point_val]
      exact sep _ (left i' hi) _ (right j' low))
  · intro x xp hx
    change x∈W at hx
    rw [split] at hx
    change x∈l.toFinset
    simp only [List.mem_toFinset,l,List.mem_cons,List.not_mem_nil,or_false]
    rcases Finset.mem_union.mp xp with ha|hb
    · rcases hx with h|h
      · rcases clean₁ x ha h with h|h|h <;> tauto
      · rcases clean₂ x ha h with h|h|h <;> tauto
    · rcases hx with h|h
      · have t : x∈B₁ := mem_filter.mpr ⟨hb,h⟩
        rw [pair₁] at t
        simp only [Finset.mem_insert,Finset.mem_singleton] at t
        tauto
      · have t : x∈B₂ := mem_filter.mpr ⟨hb,h⟩
        rw [pair₂] at t
        simp only [Finset.mem_insert,Finset.mem_singleton] at t
        tauto
  · intro i small
    change f i∈W
    have cW : c∈W := Or.inl (wedge_vertices c u m).1
    have uW : u∈W := Or.inl (wedge_vertices c u m).2.1
    have mW : m∈W := Or.inl (wedge_vertices c u m).2.2
    have vW : v∈W := Or.inr (wedge_vertices c m v).2.2
    fin_cases i <;> first
      | exact cW | exact uW | exact mW | exact vW
      | exact wide₁ a₁ | exact wide₁ b₁ | exact wide₂ d₂ | exact wide₂ e₂ | contradiction
  · intro t ht
    simp only [firstTwoTurns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h <;> subst t <;> first
      | exact (strict₁ a₁).1 | exact (strict₁ a₁).2
      | exact (strict₁ b₁).1 | exact (strict₁ b₁).2
      | exact (strict₂ d₂).1 | exact (strict₂ d₂).2
      | exact (strict₂ e₂).1 | exact (strict₂ e₂).2

end
end ConvexHoles
