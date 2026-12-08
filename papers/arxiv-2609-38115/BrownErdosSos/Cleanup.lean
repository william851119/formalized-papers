import BrownErdosSos.CleanupFiber

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section

/-- Theorem 2.3. Group the deleted edges by the root and size of their block. -/
theorem theorem2_3 {r t k : ℕ} (ht : 2≤t) (tr : t<r) (hk : 2≤k) (n : ℕ) :
    f r n ((r-t)*k+t) k ≤ g r t k n + (k-1)^2 * n.choose (t-1) := by
  apply maximum_le
  intro H un free
  let d := r-t
  obtain ⟨K,M,ks,clear,blocks,apart,cost⟩ := delete_blocks H d t k
  have roots (C : ↥M) := block_root (un.mono (blocks _ C.property).1) tr.le (blocks _ C.property).2
  choose R S spec using roots
  let root (B : Graph (Fin n)) := if h : B∈M then R ⟨B,h⟩ else ∅
  let key (B : Graph (Fin n)) := (root B,B.card)
  let keys := ((univ : Finset (Fin n)).powersetCard (t-1)) ×ˢ ((range k).erase 0)
  have maps (B) (h : B∈M) : key B∈keys := by
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_erase.mpr ⟨?_,?_⟩⟩
    · simpa [key,root,h] using (spec ⟨B,h⟩).1
    · exact (blocks B h).2.1.ne'
    · exact mem_range.mpr (blocks B h).2.2.1
  have fiber (j) (hj : j∈keys) : (∑ B∈M.filter (fun B=>key B=j),B.card) ≤ k-1 := by
    let N := M.filter (fun B=>key B=j)
    have inM {B} (h : B∈N) := (mem_filter.mp h).1
    have snd {B} (h : B∈N) : B.card=j.2 := congrArg Prod.snd (mem_filter.mp h).2
    have fst {B} (h : B∈N) : R ⟨B,inM h⟩=j.1 := by
      simpa [key,root,inM h] using congrArg Prod.fst (mem_filter.mp h).2
    obtain ⟨jr,jb⟩ := mem_product.mp hj
    have bound := block_fiber (H:=H) (d:=d) (M:=N) (R:=j.1) (show 0<t by omega)
      (show 0<k by omega) (Nat.pos_of_ne_zero (mem_erase.mp jb).1) free
      (mem_powersetCard.mp jr).2 (fun B h=>(blocks B (inM h)).1) (fun _=>snd)
      (fun B h=> (snd h) ▸ (blocks B (inM h)).2.2.2.1)
      (fun B h=>by
        obtain ⟨_,sub,sc,vc,rsub⟩ := spec ⟨B,inM h⟩
        exact ⟨_,sub,sc.trans (congrArg (remSize k) (snd h)),
          by simpa [sc,snd h] using vc, fst h ▸ rsub⟩)
      (fun _ hx _ hy ne=>apart (inM hx) (inM hy) ne)
    calc
      _ = ∑ _B∈N,j.2 := sum_congr rfl (fun _ h=>snd h)
      _ = N.card*j.2 := by simp
      _ ≤ ((k-1)/j.2)*j.2 := Nat.mul_le_mul_right _ bound
      _ ≤ k-1 := Nat.div_mul_le_self ..
  have bound := sum_le_sum fiber
  rw [sum_fiberwise_of_maps_to maps] at bound
  have num : keys.card=n.choose (t-1)*(k-1) := by
    dsimp [keys]
    rw [card_product,card_powersetCard,card_univ,Fintype.card_fin,
      card_erase_of_mem (mem_range.mpr (show 0<k by omega)),card_range]
  have loss : (∑ B∈M,B.card) ≤ (k-1)^2*n.choose (t-1) := by
    simpa [num,pow_two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bound
  have gain : K.card ≤ g r t k n := le_maximum K (un.mono ks) ⟨free.mono ks,clear⟩
  omega

end
end BrownErdosSos
