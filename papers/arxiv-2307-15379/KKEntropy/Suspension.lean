import KKEntropy.Higher
import Mathlib.Data.Finset.Option

namespace KKEntropy.Higher
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Proposition 3.5 suspends old edges at the new vertex and assigns the new
color to the old rainbow simplices. -/
def suspend (C : Coloring V d) : Coloring (Option V) (d+1) := fun S =>
  if none∈S then (C S.eraseNone).map Fin.castSucc
  else if S.eraseNone∈cliques C then some (Fin.last d) else none

theorem suspend_old (C : Coloring V d) (S : Finset (Option V)) (i : Fin d) :
    suspend C S=some i.castSucc ↔ none∈S ∧ C S.eraseNone=some i := by
  classical
  by_cases hn : none∈S
  · cases h : C S.eraseNone <;> simp [suspend,hn,h]
  · simp [suspend,hn,Fin.ne_of_lt i.castSucc_lt_last,eq_comm (a := Fin.last d) (b := i.castSucc)]

theorem suspend_new (C : Coloring V d) (S : Finset (Option V)) :
    suspend C S=some (Fin.last d) ↔ none∉S ∧ S.eraseNone∈cliques C := by
  classical
  by_cases hn : none∈S
  · cases h : C S.eraseNone <;> simp [suspend,hn,h,Fin.castSucc_ne_last]
  · simp [suspend,hn]

theorem edges_suspend_old (C : Coloring V d) (hd : 0<d) (i : Fin d) :
    edges (suspend C) i.castSucc = (edges C i).map insertNone.toEmbedding := by
  classical
  ext S
  rw [mem_edges,suspend_old,mem_map]
  constructor
  · rintro ⟨co,hn,hc⟩
    exact ⟨S.eraseNone,(mem_edges ..).mpr ⟨by rw [card_eraseNone_of_mem hn,co]; omega,hc⟩,
      (insertNone_eraseNone S).trans (insert_eq_of_mem hn)⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨co,hc⟩ := (mem_edges ..).mp he
    change (insertNone e).card=(d+1)-1 ∧ none∈insertNone e ∧ C (insertNone e).eraseNone=some i
    simp [co,hc]; omega

theorem edges_suspend_new (C : Coloring V d) :
    edges (suspend C) (Fin.last d) = (cliques C).image (fun S => S.map Function.Embedding.some) := by
  classical
  ext S
  rw [mem_edges,suspend_new,mem_image]
  constructor
  · rintro ⟨_,hn,hc⟩
    exact ⟨S.eraseNone,hc,by rw [map_some_eraseNone,erase_eq_of_notMem hn]⟩
  · rintro ⟨e,he,rfl⟩
    simp [he,cliques_uniform C e he]

omit [Fintype V] in
private theorem eraseNone_some (S : Finset (Option V)) (x : V) :
    (S.erase (some x)).eraseNone = S.eraseNone.erase x := by ext a; simp

omit [Fintype V] in
private theorem eraseNone_none (S : Finset (Option V)) :
    (S.erase none).eraseNone=S.eraseNone := by ext a; simp

theorem cliques_suspend (C : Coloring V d) (hd : 0<d) :
    cliques (suspend C) = (cliques C).map insertNone.toEmbedding := by
  classical
  ext S
  rw [mem_cliques,mem_map]
  constructor
  · rintro ⟨_,all⟩
    obtain ⟨x,_,hx⟩ := all (⟨0,hd⟩ : Fin d).castSucc
    have hn : none∈S := (mem_erase.mp ((suspend_old ..).mp hx).1).2
    obtain ⟨z,_,hz⟩ := all (Fin.last d)
    obtain ⟨absent,hc⟩ := (suspend_new ..).mp hz
    have eq : z=none := by by_contra h; exact absent (mem_erase.mpr ⟨Ne.symm h,hn⟩)
    subst z
    rw [eraseNone_none] at hc
    exact ⟨S.eraseNone,hc,(insertNone_eraseNone S).trans (insert_eq_of_mem hn)⟩
  · rintro ⟨S,hS,rfl⟩
    change (insertNone S).card=d+1 ∧ ∀ j : Fin (d+1), ∃ z∈insertNone S, suspend C ((insertNone S).erase z)=some j
    refine ⟨by simp [cliques_uniform C _ hS],?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact ⟨none,none_mem_insertNone,(suspend_new ..).mpr ⟨by simp,by simpa only [eraseNone_none,eraseNone_insertNone] using hS⟩⟩
    · obtain ⟨x,hx,hc⟩ := ((mem_cliques ..).mp hS).2 i
      exact ⟨some x,some_mem_insertNone.mpr hx,(suspend_old ..).mpr
        ⟨mem_erase.mpr ⟨by simp,none_mem_insertNone⟩,by simpa only [eraseNone_some,eraseNone_insertNone] using hc⟩⟩

end
end KKEntropy.Higher
