import ColorfulKK.FieldFrame

namespace ColorfulKK.FieldPlane
open Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- The six edges of an ordered four-set in lexicographic order. -/
def start : Fin 6→Fin 4 := ![0,0,0,1,1,2]
def stop : Fin 6→Fin 4 := ![1,2,3,2,3,3]
def det (x : Fin 4→Pt K) (e f : Fin 6) := cross (x (start e)) (x (stop e)) (x (start f)) (x (stop f))
def Legal (x : Fin 4→Pt K) := ∀e f : Fin 6,e<f→det x e f≠0

theorem legal_ne {x : Fin 4→Pt K} (h : Legal x) {e f : Fin 6} (ne : e≠f) : det x e f≠0 := by
  rcases lt_or_gt_of_ne ne with le|ge
  · exact h e f le
  · rw [det,cross_swap,neg_ne_zero]
    exact h f e ge

private theorem covers : ∀i j : Fin 4,i≠j→∃e,start e=i ∧ stop e=j ∨ start e=j ∧ stop e=i := by decide

theorem legal_injective {x : Fin 4→Pt K} (h : Legal x) : Function.Injective x := by
  intro i j same
  by_contra ne
  obtain ⟨e,match'⟩ := covers i j ne
  have zero : x (start e)=x (stop e) := by
    rcases match' with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> first | exact same | exact same.symm
  obtain ⟨f,ef⟩ := exists_ne e
  exact legal_ne h ef.symm (by simp [det,cross,zero])

def Allowed (p : Pt K) := p.1≠0 ∧ p.1≠1 ∧ p.2≠0 ∧ p.2≠1 ∧ p.1+p.2≠0 ∧ p.1+p.2≠1

theorem legal_standard (p : Pt K) : Legal ![(0,0),(1,0),(0,1),p] ↔ Allowed p := by
  constructor
  · intro h
    have x0 := h 1 2 (by decide)
    have x1 := h 1 4 (by decide)
    have y0 := h 0 2 (by decide)
    have y1 := h 0 5 (by decide)
    have s0 := h 2 3 (by decide)
    have s1 := h 3 4 (by decide)
    simp [det,start,stop,cross] at x0 x1 y0 y1 s0 s1
    refine ⟨x0,?_,y0,?_,?_,?_⟩
    · intro eq; simp [eq] at x1
    · intro eq; simp [eq] at y1
    · intro eq; apply s0; linear_combination eq
    · intro eq; apply s1; linear_combination -eq
  · rintro ⟨x0,x1,y0,y1,s0,s1⟩ e f ef
    have six : ∀i : Fin 6,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
    rcases six e with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases six f with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact False.elim ((by decide : ¬ _) ef) | skip
    all_goals intro h
    all_goals simp only [det,cross,
      show start 0=0 from rfl,
      show stop 0=1 from rfl,
      show start 1=0 from rfl,
      show stop 1=2 from rfl,
      show start 2=0 from rfl,
      show stop 2=3 from rfl,
      show start 3=1 from rfl,
      show stop 3=2 from rfl,
      show start 4=1 from rfl,
      show stop 4=3 from rfl,
      show start 5=2 from rfl,
      show stop 5=3 from rfl,
      show (![(0,0),(1,0),(0,1),p] : Fin 4→Pt K) 0=(0,0) from rfl,
      show (![(0,0),(1,0),(0,1),p] : Fin 4→Pt K) 1=(1,0) from rfl,
      show (![(0,0),(1,0),(0,1),p] : Fin 4→Pt K) 2=(0,1) from rfl,
      show (![(0,0),(1,0),(0,1),p] : Fin 4→Pt K) 3=p from rfl] at h
    all_goals first
      | exact x0 (by linear_combination h)
      | exact x0 (by linear_combination -h)
      | exact x1 (by linear_combination h)
      | exact x1 (by linear_combination -h)
      | exact y0 (by linear_combination h)
      | exact y0 (by linear_combination -h)
      | exact y1 (by linear_combination h)
      | exact y1 (by linear_combination -h)
      | exact s0 (by linear_combination h)
      | exact s0 (by linear_combination -h)
      | exact s1 (by linear_combination h)
      | exact s1 (by linear_combination -h)
      | exact one_ne_zero (by linear_combination h : (1:K)=0)

theorem legal_frame (a b c : Pt K) (ind : cross a b a c≠0) (x : Fin 4→Pt K) :
    Legal (frame a b c ∘ x) ↔ Legal x := by simp [Legal,det,Function.comp_apply,frame_cross,ind]

theorem legal_fourth (a b c : Pt K) (ind : cross a b a c≠0) (z : Pt K) :
    Legal ![a,b,c,frame a b c z] ↔ Allowed z := by
  have id : ![a,b,c,frame a b c z] = frame a b c ∘ ![(0,0),(1,0),(0,1),z] := by
    funext i; fin_cases i <;> simp
  rw [id,legal_frame a b c ind,legal_standard]

end
end ColorfulKK.FieldPlane
