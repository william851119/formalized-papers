import BoxDichotomy.PlanarGrid
import Mathlib.Data.Fintype.Pigeonhole

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {P R : Type*} {c e a : ℕ}

/-- The active labels record a translated component, an original vertex, and a
copy number. The remaining labels are isolated. -/
abbrev Labels (c : ℕ) (V : Type*) (e a : ℕ) := (Fin c × V × Fin e) ⊕ Fin a

def replicate (G : Grid P R) (w c e a : ℕ) : Grid (Labels c P e a) (Labels c R e a) where
  point p b := match p with
    | .inl (i,x,_) => 1+i.val*w+G.point x b
    | .inr _ => 0
  start s b := match s with
    | .inl (i,x,_) => 1+i.val*w+G.start x b
    | .inr _ => 1+c*w
  stop s b := match s with
    | .inl (i,x,_) => 1+i.val*w+G.stop x b
    | .inr _ => 2+c*w
  proper s b := by rcases s with ⟨i,x,j⟩|z <;> simp [G.proper]

theorem replicate_iff (G : Grid P R) (w : ℕ) (pts : ∀p,G.point p false<w)
    (rects : ∀r,G.stop r false≤w) (x : Labels c P e a) (y : Labels c R e a) :
    (G.replicate w c e a).Hit x y ↔
    ∃ (i : Fin c) (p : P) (r : R) (j j' : Fin e),
      x=.inl (i,p,j) ∧ y=.inl (i,r,j') ∧ G.Hit p r := by
  rcases x with ⟨i,p,j⟩|extra <;> rcases y with ⟨i',r,j'⟩|extra'
  · by_cases same : i=i'
    · subst i'
      constructor
      · intro h
        refine ⟨i,p,r,j,j',rfl,rfl,fun b=>?_⟩
        simpa [replicate] using h b
      · rintro ⟨i',p',r',v,v',h₁,h₂,hit⟩ b
        cases h₁; cases h₂
        simpa [replicate] using hit b
    · have notboth : ¬(G.replicate w c e a).Hit (.inl (i,p,j)) (.inl (i',r,j')) := by
        intro hit
        have lo := (hit false).1
        have hi := (hit false).2
        simp only [replicate] at lo hi
        rcases lt_or_gt_of_ne same with h|h
        · have ord := Nat.mul_le_mul_right w (show i.val+1≤i'.val from h)
          rw [Nat.succ_mul] at ord
          have := pts p
          omega
        · have ord := Nat.mul_le_mul_right w (show i'.val+1≤i.val from h)
          rw [Nat.succ_mul] at ord
          have := rects r
          omega
      simp [notboth,Ne.symm same]
  · have ord := Nat.mul_le_mul_right w i.isLt
    rw [Nat.succ_mul] at ord
    have cap := pts p
    constructor
    · intro hit
      have lo := (hit false).1
      simp [replicate] at lo
      omega
    · simp
  · constructor
    · intro h
      have lo := (h false).1
      simp [replicate] at lo
    · simp
  · constructor
    · intro h
      have lo := (h false).1
      simp [replicate] at lo
    · simp

def Avoids (G : Grid P R) (t : ℕ) : Prop := ∀ (S : Finset P) (T : Finset R),
  S.card=t → T.card=t → ¬∀ p∈S,∀r∈T,G.Hit p r

private theorem duplicate {V : Type*} (S : Finset (Labels c V e a)) (count : S.card=e+1)
    (i : Fin c) (active : ∀x∈S,∃ v j,x=.inl (i,v,j)) :
    ∃ v v' : V, v≠v' ∧ ∃j j' : Fin e,
      (.inl (i,v,j) : Labels c V e a) ∈ S ∧ .inl (i,v',j') ∈ S := by
  choose v j rep using fun x : S => active x x.prop
  have collide := Fintype.exists_ne_map_eq_of_card_lt j (by simp [count])
  obtain ⟨x,y,ne,jEq⟩ := collide
  refine ⟨v x,v y,?_,j x,j y,rep x ▸ x.prop,rep y ▸ y.prop⟩
  intro eq
  apply ne
  apply Subtype.ext
  exact (rep x).trans (by rw [eq,jEq,←rep y])

theorem replicate_avoids (G : Grid P R) (w : ℕ) (pts : ∀p,G.point p false<w)
    (rects : ∀r,G.stop r false≤w)
    (square : ∀ {p p' r r'},p≠p' → G.Hit p r → G.Hit p' r → G.Hit p r' → G.Hit p' r' → r=r') :
    (G.replicate w c e a).Avoids (e+1) := by
  intro S T sc tc complete
  obtain ⟨x,xs⟩ := card_pos.mp (show 0<S.card by omega)
  obtain ⟨y,yt⟩ := card_pos.mp (show 0<T.card by omega)
  have get := fun p hp r hr=>(replicate_iff G w pts rects p r).mp (complete p hp r hr)
  obtain ⟨i,p,r,j,k,rfl,rfl,-⟩ := get x xs y yt
  obtain ⟨p₁,p₂,pne,j₁,j₂,s₁,s₂⟩ := duplicate S sc i (by
    intro x hx
    obtain ⟨i',v,v',j',k',eq,agree,-⟩ := get x hx _ yt
    cases agree
    exact ⟨_,_,eq⟩)
  obtain ⟨r₁,r₂,rne,k₁,k₂,t₁,t₂⟩ := duplicate T tc i (by
    intro y hy
    obtain ⟨i',v,v',j',k',agree,eq,-⟩ := get _ xs y hy
    cases agree
    exact ⟨_,_,eq⟩)
  have base {p r j k} (hp : Sum.inl (i,p,j)∈S) (hr : Sum.inl (i,r,k)∈T) : G.Hit p r := by
    obtain ⟨_,_,_,_,_,h₁,h₂,hit⟩ := get _ hp _ hr
    cases h₁; cases h₂
    exact hit
  exact rne (square pne (base s₁ t₁) (base s₂ t₁) (base s₁ t₂) (base s₂ t₂))

end Grid
end
end BoxDichotomy
