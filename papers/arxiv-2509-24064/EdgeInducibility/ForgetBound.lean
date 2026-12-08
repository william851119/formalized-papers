import EdgeInducibility.Plain
import EdgeInducibility.DensityScale

namespace EdgeInducibility.LocalGraph
open Finset Filter
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Forgetting signs and multiplicities takes each induced local copy to an
ordinary induced copy of the underlying simple graph on the same vertex set. -/
theorem copy_forgets (L : LocalGraph V) (H : LocalGraph W) :
    L.copySets H⊆EdgeInducibility.copySets L.forget H.forget := by
  intro S h
  obtain ⟨e⟩ := mem_copySets.mp h
  apply (EdgeInducibility.mem_copySets ..).mpr
  refine ⟨{ toEquiv:=e.vertex, map_rel_iff':=?_ }⟩
  intro u v
  constructor
  · rintro ⟨i,j,p⟩
    refine ⟨(e.signs u).symm i,(e.signs v).symm j,?_⟩
    rw [e.preserves]
    simp only [Equiv.apply_symm_apply]
    exact p
  · rintro ⟨i,j,p⟩
    refine ⟨e.signs u i,e.signs v j,?_⟩
    exact (e.preserves u v i j) ▸ p

theorem inducibility_le_forget (L : LocalGraph V) :
    L.inducibility false≤vertexInducibility L.forget := by
  have pointwise (n : ℕ) : L.extremum n false≤vertexExtremum L.forget n := by
    obtain ⟨H,_,eq⟩ := L.extremum_attained n false
    rw [←eq]
    exact (card_le_card (copy_forgets L H)).trans (by simpa only [EdgeInducibility.copies,Fintype.card_fin] using copies_le_vertexExtremum L.forget H.forget)
  have ub (n : ℕ) : vertexExtremum L.forget n≤n.choose (Fintype.card V) := by
    obtain ⟨K,h⟩ := vertexExtremum_attained L.forget n
    simpa only [←h,Fintype.card_fin] using EdgeInducibility.copies_le_choose L.forget K
  apply limsup_le_limsup
    (Eventually.of_forall (fun n:ℕ=>div_le_div_of_nonneg_right (show (L.extremum n false:ℝ)≤vertexExtremum L.forget n by exact_mod_cast pointwise n)
      (Nat.cast_nonneg (α:=ℝ) (n.choose (Fintype.card V)))))
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (fun n:ℕ=>show 0≤(L.extremum n false:ℝ)/(n.choose (Fintype.card V):ℝ) by positivity)))
    (isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall (fun n:ℕ=>div_le_one_of_le₀ (by exact_mod_cast ub n) (Nat.cast_nonneg _))))

end
end EdgeInducibility.LocalGraph
