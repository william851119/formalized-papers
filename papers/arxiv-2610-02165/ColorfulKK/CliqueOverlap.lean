import ColorfulKK.CliqueSupport
import ColorfulKK.ExtensionMixture

namespace ColorfulKK.Clique
open CliquePowers.Entropy EntropyTuran.Mixture Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r k : ℕ} (G : Graph V r)

/-- Diagonal indices stand for vertex resamples and off-diagonal indices
for color-preserving resamples. -/
def component (P : Law (Tuple V k)) (p : Fin k × Fin k) :=
  if p.1 = p.2 then vertexResample P p.1 else colorResample G P p.1 p.2

theorem component_vertex {P : Law (Tuple V k)} {x : Tuple V k} {v : V} (p : Fin k × Fin k)
    (hp : 0 < (component G P p).mass (x,v)) : 0 < (vertexResample P p.1).mass (x,v) := by
  unfold component at hp
  split at hp
  · exact hp
  · exact color_support_subset G P _ _ _ _ hp

theorem component_overlap {P : Law (Tuple V k)} (valid : Supported G P) (hk : 4 ≤ k) :
    overlapAtMost k (component G P) := by
  rintro ⟨x,v⟩
  let S := univ.filter (fun p => 0 < (component G P p).mass (x,v))
  change S.card ≤ k
  have owner {p} (hp : p ∈ S) := component_vertex G p (mem_filter.mp hp).2
  have restrict {a b : Fin k} (ab : a ≠ b) (hab : (a,b) ∈ S) {l}
      (h : 0 < (vertexResample P l).mass (x,v)) : l = a ∨ l = b := by
    have hz : 0 < (colorResample G P a b).mass (x,v) := by
      simpa [component, ab] using (mem_filter.mp hab).2
    by_contra! hn
    exact claim5_5 G valid ab hn.1.symm hn.2.symm x v hz h
  by_cases off : ∃ a b : Fin k, a ≠ b ∧ (a,b) ∈ S
  · obtain ⟨a,b,ab,hab⟩ := off
    have first {p} (hp : p ∈ S) := restrict ab hab (owner hp)
    by_cases second : 0 < (vertexResample P b).mass (x,v)
    · let I : Finset (Fin k) := {a,b}
      have sub : S ⊆ I ×ˢ I := by
        rintro ⟨c,e⟩ h
        have hc : c = a ∨ c = b := first h
        have he : e = a ∨ e = b := by
          by_cases ce : c = e
          · simpa [←ce] using hc
          · have ha := restrict ce h (owner hab)
            have hb := restrict ce h second
            change a = c ∨ a = e at ha
            grind
        apply mem_product.mpr
        exact ⟨by simpa [I] using hc, by simpa [I] using he⟩
      have bound := card_le_card sub
      simp [I, ab, card_product] at bound
      omega
    · have sub : S ⊆ ({a} : Finset (Fin k)) ×ˢ univ := by
        rintro ⟨c,e⟩ h
        rcases first h with eq|eq
        · apply mem_product.mpr
          exact ⟨mem_singleton.mpr eq, mem_univ _⟩
        · exact False.elim (second (eq ▸ owner h))
      simpa [card_product] using card_le_card sub
  · have sub : S ⊆ univ.image (fun i : Fin k => (i,i)) := by
      rintro ⟨a,b⟩ h
      have eq : a = b := by by_contra ne; exact off ⟨a,b,ne,h⟩
      subst b
      exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
    simpa using (card_le_card sub).trans card_image_le

end
end ColorfulKK.Clique
