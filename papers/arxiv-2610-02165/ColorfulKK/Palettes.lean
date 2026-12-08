import ColorfulKK.ObservedColors
import ColorfulKK.UniformRows

namespace ColorfulKK.Triangle
open Finset CliquePowers CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def onePalette (a : Ω G) := (available G (G.pair 0 2 a)).erase (G.edgeColor 0 1 a)
def twoPalette (a : Ω G) := (available G (G.pair 0 1 a)).offDiag

omit [DecidableEq V] in
private theorem in_colors {c : Option (Fin r)} (h : c.isSome=true) : c∈univ.image (some : Fin r→_) := by
  cases c <;> simp_all

omit [DecidableEq V] in
theorem onePalette_size (a : Ω G) : (onePalette G a).card=r-2 := by
  have ins : G.edgeColor 0 1 a∈available G (G.pair 0 2 a) := mem_erase.mpr
    ⟨G.proper_at a (by decide : (0:Fin 3)≠1) (by decide : (0:Fin 3)≠2) (by decide),
      in_colors (G.colored a (by decide : (0:Fin 3)≠1))⟩
  rw [onePalette,card_erase_of_mem ins,available_size G a 0 2 (by decide)]; omega

omit [DecidableEq V] in
theorem twoPalette_size (a : Ω G) : (twoPalette G a).card=(r-1)*(r-2) := by
  rw [twoPalette,offDiag_card,available_size G a 0 1 (by decide),show r-2=r-1-1 by omega]
  simp [Nat.mul_sub]

omit [DecidableEq V] in
theorem onePalette_member {a : Ω G} {v : V} (candidate : Candidate G 1 a v) :
    freshOne G (a,v)∈onePalette G a := by
  obtain ⟨b,e,rfl⟩ := candidate
  have restEq : G.pair 0 2 a=G.pair 0 2 b := congrArg Prod.fst e
  have a0 : G.vertex 0 a=G.vertex 0 b := congrArg Prod.fst restEq
  have a2 : G.vertex 2 a=G.vertex 2 b := congrArg Prod.snd restEq
  have ans : G.edgeColor 0 1 a=G.edgeColor 0 1 b := congrArg Prod.fst (congrArg Prod.snd e)
  simp only [onePalette,available,restEq,mem_erase,freshOne,a2,ans]
  change G.edgeColor 2 1 b≠G.edgeColor 0 1 b ∧ G.edgeColor 2 1 b≠G.edgeColor 0 2 b ∧ _
  constructor
  · rw [G.edgeColor_comm 2 1,G.edgeColor_comm 0 1]
    exact G.proper_at b (by decide : (1:Fin 3)≠2) (by decide : (1:Fin 3)≠0) (by decide)
  constructor
  · rw [G.edgeColor_comm 0 2]
    exact G.proper_at b (by decide : (2:Fin 3)≠1) (by decide : (2:Fin 3)≠0) (by decide)
  · exact in_colors (G.colored b (by decide : (2:Fin 3)≠1))

omit [DecidableEq V] in
theorem twoPalette_member {a : Ω G} {v : V} (candidate : Candidate G 2 a v) :
    freshTwo G (a,v)∈twoPalette G a := by
  obtain ⟨b,e,rfl⟩ := candidate
  have restEq : G.pair 0 1 a=G.pair 0 1 b := congrArg Prod.fst e
  have a0 : G.vertex 0 a=G.vertex 0 b := congrArg Prod.fst restEq
  have a1 : G.vertex 1 a=G.vertex 1 b := congrArg Prod.snd restEq
  simp only [twoPalette,available,restEq,mem_offDiag,freshTwo,a0,a1,mem_erase]
  change (G.edgeColor 0 2 b≠G.edgeColor 0 1 b ∧ _) ∧ (G.edgeColor 1 2 b≠G.edgeColor 0 1 b ∧ _) ∧
    G.edgeColor 0 2 b≠G.edgeColor 1 2 b
  refine ⟨⟨G.proper_at b (by decide) (by decide) (by decide),in_colors (G.colored b (by decide : (0:Fin 3)≠2))⟩,⟨?_,in_colors (G.colored b (by decide : (1:Fin 3)≠2))⟩,?_⟩
  · rw [G.edgeColor_comm 0 1]
    exact G.proper_at b (by decide : (1:Fin 3)≠2) (by decide : (1:Fin 3)≠0) (by decide)
  · rw [G.edgeColor_comm 0 2,G.edgeColor_comm 1 2]
    exact G.proper_at b (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1) (by decide)

def paletteLaw (hr : 3≤r) (a : Ω G) := uniform (onePalette G a)
  (card_pos.mp (by rw [onePalette_size]; omega))

def palettePairLaw (hr : 3≤r) (a : Ω G) := uniform (twoPalette G a)
  (card_pos.mp (by rw [twoPalette_size]; exact Nat.mul_pos (by omega) (by omega)))

end
end ColorfulKK.Triangle
