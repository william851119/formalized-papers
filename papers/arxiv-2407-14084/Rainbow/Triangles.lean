import Rainbow

/-! Correspondence between the unordered triples counted by T in Theorem 1.1
and the vertex labeling used in §2.1. -/

namespace Rainbow

variable {V : Type u} {g : Graph V}

/-- The unordered set of vertices of a triple. -/
def vertices (a b c : V) : V → Prop := fun v => v = a ∨ v = b ∨ v = c

/-- An unordered vertex set forming a clique with three distinct edge colors.
The presenting vertices have no prescribed color order. -/
def IsRainbow (g : Graph V) (s : V → Prop) : Prop :=
  ∃ a b c, s = vertices a b c ∧ ∃ i j k : Color,
    g.color a b = some i ∧ g.color b c = some j ∧ g.color a c = some k ∧
    i ≠ j ∧ j ≠ k ∧ i ≠ k

theorem ordered_isRainbow {a b c : V} (h : Ordered g a b c) : IsRainbow g (vertices a b c) :=
  ⟨a, b, c, rfl, .blue, .red, .green, h.1, h.2.1, h.2.2, by decide, by decide, by decide⟩

private theorem orient {s : V → Prop} (h : IsRainbow g s) :
    ∃ x y z, s = vertices x y z ∧ Ordered g x y z := by
  rcases h with ⟨a, b, c, rfl, i, j, k, hab, hbc, hac, hij, hjk, hik⟩
  have hba := g.symm a b
  have hcb := g.symm b c
  have hca := g.symm a c
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals
    first
    | exact ⟨a, b, c, rfl, by grind [Ordered]⟩
    | exact ⟨a, c, b, by funext v; apply propext; grind [vertices], by grind [Ordered]⟩
    | exact ⟨b, a, c, by funext v; apply propext; grind [vertices], by grind [Ordered]⟩
    | exact ⟨b, c, a, by funext v; apply propext; grind [vertices], by grind [Ordered]⟩
    | exact ⟨c, a, b, by funext v; apply propext; grind [vertices], by grind [Ordered]⟩
    | exact ⟨c, b, a, by funext v; apply propext; grind [vertices], by grind [Ordered]⟩

private theorem orientation_unique {a b c p q r : V} (one : Ordered g a b c)
    (two : Ordered g p q r) (eqs : vertices a b c = vertices p q r) :
    p = a ∧ q = b ∧ r = c := by
  have membership (v : V) : vertices p q r v → vertices a b c v := by rw [eqs]; exact id
  have hp := membership p (Or.inl rfl)
  have hq := membership q (Or.inr (Or.inl rfl))
  have hr := membership r (Or.inr (Or.inr rfl))
  have hab := g.symm a b
  have hbc := g.symm b c
  have hac := g.symm a c
  have ha := g.loopless a
  have hb := g.loopless b
  have hc := g.loopless c
  grind [vertices, Ordered]

/-- Labeling an unordered rainbow triangle by opposite edge colors gives exactly
one ordered triple, with no factor of six in the triangle count. -/
theorem exists_unique_orientation {s : V → Prop} (h : IsRainbow g s) :
    ∃ x y z, s = vertices x y z ∧ Ordered g x y z ∧
      ∀ p q r, s = vertices p q r → Ordered g p q r → p = x ∧ q = y ∧ r = z := by
  obtain ⟨x, y, z, hs, ho⟩ := orient h
  exact ⟨x, y, z, hs, ho, fun _ _ _ hset hord => orientation_unique ho hord (hs.symm.trans hset)⟩

end Rainbow
