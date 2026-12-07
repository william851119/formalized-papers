import EmptyBoxes.Limit
import Mathlib.Order.Interval.Set.Infinite

namespace EmptyBoxes
open Finset
open scoped Classical
noncomputable section

theorem dispersion_le {d : ℕ} {P : Finset (Point d)} {B : ℝ} (pos : 0≤B)
    (cap : ∀ b : Box d, b.InUnit → b.EmptyOf P → b.vol≤B) : dispersion P≤B := by
  let S := {v : ℝ | ∃ b : Box d, b.InUnit ∧ b.EmptyOf P ∧ b.vol=v}
  change sSup S≤B
  rcases S.eq_empty_or_nonempty with empty|nonempty
  · simpa [empty] using pos
  · apply csSup_le nonempty
    rintro _ ⟨b,unit,miss,rfl⟩
    exact cap b unit miss

theorem minDispersion_le_set {d n : ℕ} (P : Finset (Point d)) (size : P.card=n)
    (unit : ∀ x∈P, inCube x) : minDispersion d n≤dispersion P := by
  unfold minDispersion
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro v ⟨Q,_,_,rfl⟩
    exact dispersion_nonneg Q
  · exact ⟨P,size,unit,rfl⟩

theorem pad_points {d : ℕ} (hd : 0<d) (P : Finset (Point d)) (unit : ∀ x∈P,inCube x)
    (m : ℕ) : ∃ Q : Finset (Point d), P⊆Q ∧ Q.card=P.card+m ∧ ∀ x∈Q,inCube x := by
  induction m with
  | zero => exact ⟨P,Subset.rfl,by simp,unit⟩
  | succ m ih =>
    obtain ⟨Q,sub,size,cube⟩ := ih
    let i : Fin d := ⟨0,hd⟩
    obtain ⟨t,ht,new⟩ := (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).exists_notMem_finset
      (Q.image (fun x => x i))
    let x : Point d := fun _ => t
    have fresh : x∉Q := fun hx => new (mem_image.mpr ⟨x,hx,rfl⟩)
    refine ⟨insert x Q,sub.trans (subset_insert _ _),by simp [fresh,size,Nat.add_assoc],?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact fun _ => ⟨ht.1.le,ht.2.le⟩
    · exact cube y hy

theorem minDispersion_le_of_card_le {d n : ℕ} (hd : 0<d) {P : Finset (Point d)}
    (size : P.card≤n) (unit : ∀ x∈P,inCube x) : minDispersion d n≤dispersion P := by
  obtain ⟨Q,sub,card,cube⟩ := pad_points hd P unit (n-P.card)
  apply (minDispersion_le_set Q (by omega) cube).trans
  apply dispersion_le (dispersion_nonneg P)
  intro b u h
  exact volume_le_dispersion u (fun x hx => h x (sub hx))

end
end EmptyBoxes
