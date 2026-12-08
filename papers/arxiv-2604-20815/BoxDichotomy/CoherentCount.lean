import BoxDichotomy.CoherentLift
import Mathlib.Data.Fintype.Prod

namespace BoxDichotomy.Grid
open Finset
open scoped Classical
noncomputable section
variable {D P V : Type*} [Fintype D] [Fintype P] [Fintype V]

omit [Fintype D] [Fintype P] in
theorem family_free (G : Grid V V) {t : ℕ} (pos : 0<t) (free : G.Avoids t)
    {k l : P} (kl : k≠l) {a b : D} (ab : a≠b) (F : P→Finset D) :
    Free (G.family k l a b F) t := by
  rintro ⟨S,card,all⟩
  apply free (S k) (S l) (card k) (card l)
  intro p hp r hr
  choose pick inSet using fun i=>Finset.card_pos.mp ((card i).symm ▸ pos)
  let v := Function.update (Function.update pick k p) l r
  have e : Edge (G.family k l a b F) v := all v (by
    intro i
    by_cases a : i=l
    · subst i; simpa [v] using hr
    · by_cases b : i=k
      · subst i; simpa [v,kl] using hp
      · simpa [v,a,b] using inSet i)
  simpa [v,kl] using (G.family_edge kl ab F v).mp e

private def remaining (k l : P) := (univ.erase k).erase l

private def fill {k l : P} (v : V×V) (w : ↥(remaining k l)→V) (i : P) : V :=
  if h : i=k then v.1 else if h' : i=l then v.2 else w ⟨i,by simp [remaining,h,h']⟩

omit [Fintype D] in
private def edgeEquiv (G : Grid V V) {k l : P} (kl : k≠l) {a b : D} (ab : a≠b) (F : P→Finset D) :
    {v:P→V // Edge (G.family k l a b F) v} ≃
      {v:V×V // G.Hit v.1 v.2} × (↥(remaining k l)→V) where
  toFun v := (⟨(v.val k,v.val l),(G.family_edge kl ab F _).mp v.prop⟩,fun i=>v.val i.val)
  invFun
    | (⟨v,hit⟩,w) => ⟨fill v w,(G.family_edge kl ab F _).mpr (by simpa [fill,kl.symm] using hit)⟩
  left_inv := by
    rintro ⟨v,e⟩
    apply Subtype.ext
    funext i
    by_cases a : i=k <;> by_cases b : i=l <;> simp [fill,a,b,kl.symm]
  right_inv := by
    rintro ⟨⟨⟨p,r⟩,hit⟩,w⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [fill,kl.symm]
    · funext i
      have hi := i.prop
      simp only [remaining,mem_erase,mem_univ,and_true] at hi
      simp [fill,hi]

omit [Fintype D] in
theorem family_count (G : Grid V V) {k l : P} (kl : k≠l) {a b : D} (ab : a≠b) (F : P→Finset D) :
    edgeCount (G.family k l a b F) = G.incidenceCount*Fintype.card V^(Fintype.card P-2) := by
  have rest : (remaining k l).card=Fintype.card P-2 := by
    rw [remaining,card_erase_of_mem (by simp [kl.symm]),card_erase_of_mem (mem_univ k),card_univ]
    omega
  have sz := Fintype.card_congr (G.edgeEquiv kl ab F)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,rest] at sz
  exact (Fintype.card_subtype _).symm.trans sz

end
end BoxDichotomy.Grid
