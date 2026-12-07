import UniformWitnesses.BlockPiercing
import UniformWitnesses.BlockLayout

namespace UniformWitnesses
open Finset Construction
open scoped Classical
noncomputable section

/-- Theorem 1.6, including the endpoint k=1 and both finite ground-set requirements. -/
theorem theorem1_6 {n d s k : ℕ} (kp : 0<k) (sp : 0<s) (half : d<2*s)
    (width : s+k≤d+1) (blocks : k+(k-1)*s≤n) (room : d+2*k-1≤n) :
    ∃ F : Finset (Finset (Fin n)), Uniform F (d+1) ∧ UniformWitness F s ∧
      F.card=(n-1).choose d ∧ Piercing F k := by
  have ck : k-1+1=k := by omega
  obtain ⟨M,pc⟩ := exists_blocks (a:=k-1) (s:=s) (n:=n) (by rwa [ck])
  have kc : M.K.card=k := by simp only [Blocks.K,card_insert_of_notMem M.fresh,pc,ck]
  have uc : (univ\M.K).card=n-k := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,kc]
  refine ⟨M.F d,family_uniform M.K M.owner d,M.witnesses half (by omega),?_,?_⟩
  · simpa only [Blocks.F,Blocks.K,Fintype.card_fin] using
      family_card M.owner M.z (mem_insert_self _ _) M.owner_mem d
  · rw [←kc]
    exact M.piercing sp (by omega) half (by omega)

end
end UniformWitnesses
