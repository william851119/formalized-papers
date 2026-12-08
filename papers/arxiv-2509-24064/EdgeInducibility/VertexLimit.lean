import EdgeInducibility.Extrema
import EdgeInducibility.IteratedBound
import EdgeInducibility.Plain

namespace EdgeInducibility
open Finset SimpleGraph Real Filter
open scoped Classical Topology
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)

omit [Fintype V] in
private theorem avoiding_count (T : Set W) (p : W → Prop) (eq : ∀ w,w∈T ↔ p w) :
    ((copySets G H).filter (fun S => ∀ v∈S,p v)).card≤copies G (H.induce T) := by
  let F := (copySets G H).filter (fun S => ∀ v∈S,p v)
  let f (S : F) : Finset T := S.val.subtype (·∈T)
  have contained (S : F) (v : W) (hv : v∈S.val) : v∈T := (eq v).mpr ((mem_filter.mp S.prop).2 v hv)
  have inside (S : F) : f S∈copySets G (H.induce T) := by
    obtain ⟨e⟩ := (mem_copySets ..).mp (mem_filter.mp S.prop).1
    let back : H.induce (S.val:Set W) ≃g (H.induce T).induce (f S:Set T) := {
      toEquiv := {
        toFun := fun v => ⟨⟨v.val,contained S _ v.prop⟩,mem_subtype.mpr v.prop⟩
        invFun := fun v => ⟨v.val.val,mem_subtype.mp v.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
    exact (mem_copySets ..).mpr ⟨e.trans back⟩
  let emb : F ↪ copySets G (H.induce T) := ⟨fun S => ⟨f S,inside S⟩,by
    intro S U he
    have same : f S=f U := congrArg Subtype.val he
    apply Subtype.ext
    ext v
    by_cases hv : v∈T
    · have iff := Finset.ext_iff.mp same (⟨v,hv⟩ : T)
      simpa only [f,mem_subtype] using iff
    · exact ⟨fun h => (hv (contained S _ h)).elim,fun h => (hv (contained U _ h)).elim⟩⟩
  exact le_of_eq_of_le (Fintype.card_coe F).symm ((Fintype.card_le_of_embedding emb).trans_eq (Fintype.card_coe _))

/-- Count each induced copy in all one-vertex deletions that preserve it. -/
theorem vertex_deletion (n : ℕ) : vertexExtremum G (n+1)*(n+1-Fintype.card V)≤(n+1)*vertexExtremum G n := by
  obtain ⟨H,eq⟩ := vertexExtremum_attained G (n+1)
  let C := copySets G H
  have avoiding (v : Fin (n+1)) : (C.filter (fun S => v∉S)).card≤vertexExtremum G n := by
    let T : Set (Fin (n+1)) := {u | u≠v}
    have h := avoiding_count G H T (fun u => u≠v) (fun _ => Iff.rfl)
    have cardT : Fintype.card T=n := by
      have count : Fintype.card {u : Fin (n+1) // u≠v}=n := by rw [Fintype.card_subtype_compl]; simp
      exact (Fintype.card_congr (Equiv.refl T)).trans count
    have bound : copies G (H.induce T)≤vertexExtremum G n := by
      convert! copies_le_vertexExtremum G (H.induce T) using 1
      congr 1
      exact cardT.symm
    have adjusted : _ ≤ vertexExtremum G n := h.trans (by
      convert! bound using 1
      congr!)
    simpa [C] using adjusted
  have complement (S : Finset (Fin (n+1))) (h : S∈C) :
      (univ.filter (fun v => v∉S)).card=n+1-Fintype.card V := by
    rw [show (univ.filter (fun v => v∉S))=univ\S by ext; simp,card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ,Fintype.card_fin,card_copy G H h]
  calc
    _ = ∑ S∈C,(univ.filter (fun v => v∉S)).card := by
      rw [←eq]
      simp only [sum_congr rfl complement,sum_const,nsmul_eq_mul]
      rfl
    _ = ∑ v,(C.filter (fun S => v∉S)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ _ := by simpa using sum_le_sum (s:=univ) (fun v _ => avoiding v)

theorem vertex_density_tendsto : Tendsto (fun n : ℕ => (vertexExtremum G n:ℝ)/(n.choose (Fintype.card V):ℝ))
    atTop (𝓝 (vertexInducibility G)) := by
  let k := Fintype.card V
  let f (n : ℕ) := (vertexExtremum G n:ℝ)/(n.choose k:ℝ)
  have next (n : ℕ) (hk : k≤n) : f (n+1)≤f n := by
    have step := vertex_deletion G n
    have choose := Nat.choose_mul_succ_eq n k
    have pos := Nat.choose_pos hk
    have pos' := Nat.choose_pos (hk.trans n.le_succ)
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr pos') (Nat.cast_pos.mpr pos)).mpr
    exact_mod_cast (show vertexExtremum G (n+1)*n.choose k≤vertexExtremum G n*(n+1).choose k by
      apply (Nat.mul_le_mul_right_iff (show 0<n+1-k by omega)).mp
      calc
        _ = (vertexExtremum G (n+1)*(n+1-k))*n.choose k := by ring
        _ ≤ ((n+1)*vertexExtremum G n)*n.choose k := Nat.mul_le_mul_right _ step
        _ = _ := by rw [Nat.mul_assoc (vertexExtremum G n),←choose]; ring)
  have anti : Antitone (fun n => f (n+k)) := by
    apply antitone_nat_of_succ_le
    intro n
    simpa only [Nat.succ_add] using next (n+k) (Nat.le_add_left ..)
  have low : BddBelow (Set.range (fun n => f (n+k))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    dsimp [f]; positivity
  have lim := (tendsto_add_atTop_iff_nat k).mp (tendsto_atTop_ciInf anti low)
  change Tendsto f atTop (𝓝 (limsup f atTop))
  rw [lim.limsup_eq]
  exact lim

/-- The ordinary iterated blowup lower bound recalled in the introduction. -/
theorem vertex_iterated_lower (hk : 2≤Fintype.card V) :
    ((Fintype.card V).factorial:ℝ)/((Fintype.card V:ℝ)^(Fintype.card V)-Fintype.card V)≤vertexInducibility G := by
  simpa only [LocalGraph.plain_inducibility] using
    (LocalGraph.plain G).acyclic_iterated_bound (LocalGraph.plain_acyclic G) hk

end
end EdgeInducibility
