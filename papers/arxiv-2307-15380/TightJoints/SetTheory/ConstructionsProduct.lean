import TightJoints.SetTheory.Blowup

namespace TightJoints.SetTheory.K4
open Finset Function
open scoped Classical
noncomputable section

/-- The three perfect matchings of a single K₄. -/
def edge : Fin 3→Fin 2→Finset (Fin 4) :=
  ![![{0,1},{2,3}],![{0,2},{1,3}],![{0,3},{1,2}]]

def triangle (v : Fin 4) := univ.erase v
def choice (c : Fin 3) (v : Fin 4) : Fin 2 := if v∈edge c 0 then 1 else 0

theorem edge_card : ∀ c b,(edge c b).card=2 := by decide +kernel
theorem edge_distinct : ∀ c b c' b', edge c b=edge c' b' → c=c' ∧ b=b' := by decide +kernel
theorem triangle_card : ∀v,(triangle v).card=3 := by decide +kernel
theorem triangle_distinct : ∀v w,triangle v=triangle w → v=w := by decide +kernel
theorem edge_in_triangle : ∀ c v,edge c (choice c v)⊆triangle v := by decide +kernel
theorem missing_disjoint : ∀ c c' v,c≠c' →
    Disjoint (triangle v\edge c (choice c v)) (triangle v\edge c' (choice c' v)) := by decide +kernel

variable {k : ℕ}

/-- Take one face from each of the k disjoint copies of K₄. -/
def assemble (f : Fin k→Finset (Fin 4)) : Finset (Fin k×Fin 4) :=
  univ.biUnion fun i => (f i).image (Prod.mk i)

theorem mem_assemble (f : Fin k→Finset (Fin 4)) (i : Fin k) (v : Fin 4) :
    (i,v)∈assemble f ↔ v∈f i := by simp [assemble]

theorem assemble_inj : Injective (@assemble k) := by
  intro f g eq
  funext i
  ext v
  rw [←mem_assemble,eq,mem_assemble]

theorem assemble_card (f : Fin k→Finset (Fin 4)) :
    (assemble f).card=∑ i,(f i).card := by
  rw [assemble,card_biUnion]
  · simp [card_image_of_injective _ (Prod.mk_right_injective _)]
  · intro i _ j _ ne
    apply disjoint_left.mpr
    rintro _ ha hb
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    obtain ⟨w,_,eq⟩ := mem_image.mp hb
    exact ne (congrArg Prod.fst eq).symm

def joints (k : ℕ) := univ.image fun f : Fin k→Fin 4 => assemble (fun i => triangle (f i))
def flats (k : ℕ) (c : Fin 3) := univ.image fun f : Fin k→Fin 2 => assemble (fun i => edge c (f i))

theorem joints_card : (joints k).card=4^k := by
  rw [joints,card_image_of_injective,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  intro f g eq
  exact funext (fun i => triangle_distinct _ _ (congrFun (assemble_inj eq) i))

theorem flats_card (c : Fin 3) : (flats k c).card=2^k := by
  rw [flats,card_image_of_injective,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  intro f g eq
  exact funext (fun i => (edge_distinct _ _ _ _ (congrFun (assemble_inj eq) i)).2)

theorem joints_uniform {S} (mem : S∈joints k) : S.card=3*k := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp mem
  simp [assemble_card,triangle_card,Nat.mul_comm]

theorem flats_uniform {S} {c : Fin 3} (mem : S∈flats k c) : S.card=2*k := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp mem
  simp [assemble_card,edge_card,Nat.mul_comm]

theorem flats_disjoint (hk : 0<k) {c c' : Fin 3} (ne : c≠c') :
    Disjoint (flats k c) (flats k c') := by
  apply disjoint_left.mpr
  rintro _ hS hT
  obtain ⟨f,_,rfl⟩ := mem_image.mp hS
  obtain ⟨g,_,eq⟩ := mem_image.mp hT
  exact ne (edge_distinct _ _ _ _ (congrFun (assemble_inj eq) ⟨0,hk⟩)).1.symm

/-- In every block, its triangle contains one edge of each color, and the
three omitted vertices are distinct. -/
theorem colored_system (k : ℕ) :
    JointSystem (r:=3) (fun _ => k) (fun _ => 1) 0 (joints k) (flats k) := by
  have dim : dimension (fun _ : Fin 3 => k) (fun _=>1)=3*k := by simp [dimension,Nat.mul_comm]
  constructor
  · intro c S mem
    rw [dim,flats_uniform mem]; dsimp; omega
  · intro P mem
    obtain ⟨f,_,rfl⟩ := mem_image.mp mem
    let p := assemble fun i => triangle (f i)
    let e (c : Fin 3) := assemble fun i => edge c (choice c (f i))
    have good (c) : e c∈flats k c := mem_image_of_mem _ (mem_univ (fun i => choice c (f i)))
    have sub (c) : e c⊆p := by
      rintro ⟨i,v⟩ hv
      exact (mem_assemble _ i v).mpr (edge_in_triangle c (f i) ((mem_assemble (fun j => edge c (choice c (f j))) i v).mp hv))
    have size : p.card=3*k := joints_uniform (mem_image_of_mem _ (mem_univ f))
    refine ⟨by simpa [dim] using size,fun a => e a.1,fun a => ?_,?_⟩
    · refine ⟨good _,sub _,?_⟩
      change (p\e a.fst).card=_
      change (p\e a.fst).card=k
      rw [card_sdiff_of_subset (sub _),size,flats_uniform (good _)]
      omega
    · rintro ⟨c,a⟩ ⟨c',b⟩ ne
      have diff : c≠c' := by rintro rfl; exact ne (congrArg (Sigma.mk c) (Subsingleton.elim _ _))
      apply disjoint_left.mpr
      rintro ⟨i,v⟩ hp hq
      change (i,v)∈p\e c at hp
      change (i,v)∈p\e c' at hq
      have localMem (c : Fin 3) (h : (i,v)∈p\e c) :
          v∈triangle (f i)\edge c (choice c (f i)) := by
        simpa only [p,e,mem_sdiff,mem_assemble] using h
      exact disjoint_left.mp (missing_disjoint c c' (f i) diff) (localMem c hp) (localMem c' hq)

def allFlats (k : ℕ) := univ.biUnion (flats k)

theorem allFlats_card (hk : 0<k) : (allFlats k).card=3*2^k := by
  rw [allFlats,card_biUnion (fun c _ c' _ diff => flats_disjoint hk diff)]
  simp [flats_card]

theorem uncolored_system (k : ℕ) :
    JointSystem (r:=1) (fun _ => k) (fun _ => 3) 0 (joints k) (fun _ => allFlats k) := by
  have dim : dimension (fun _ : Fin 1 => k) (fun _=>3)=3*k := by simp [dimension,Nat.mul_comm]
  constructor
  · intro _ S mem
    obtain ⟨c,_,mc⟩ := mem_biUnion.mp mem
    rw [flats_uniform mc,dim]; dsimp; omega
  · intro P mem
    obtain ⟨_,E,sel,dis⟩ := (colored_system k).2 P mem
    let idx (a : Slot (fun _ : Fin 1=>3)) : Slot (fun _ : Fin 3=>1) := ⟨a.2,0⟩
    refine ⟨by simpa [dim] using joints_uniform mem,fun a => E (idx a),fun a => ?_,?_⟩
    · exact ⟨mem_biUnion.mpr ⟨_,mem_univ _,(sel (idx a)).1⟩,(sel (idx a)).2⟩
    · intro a b ne
      apply dis
      rintro eq
      have eq' : a.2=b.2 := congrArg Sigma.fst eq
      obtain ⟨a,i⟩ := a
      obtain ⟨b,j⟩ := b
      obtain rfl : a=b := Subsingleton.elim _ _
      exact ne (congrArg (Sigma.mk a) eq')

end
end TightJoints.SetTheory.K4
