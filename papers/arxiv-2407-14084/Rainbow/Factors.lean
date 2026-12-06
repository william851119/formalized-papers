import Rainbow

/-! Finite counting consequences of the injection, expressed initially as
bijections of types. These decompositions work for arbitrary vertex types. -/

namespace Rainbow.Counting

variable {V : Type u} {g : Graph V} {x : V}

abbrev Neighbors (g : Graph V) (x : V) (color : Color) :=
  {y : V // g.color x y = some color}

abbrev Rooted (g : Graph V) (x : V) :=
  {p : V × V // Ordered g x p.1 p.2}

abbrev Edges (g : Graph V) (color : Color) :=
  {e : V → Prop // ∃ a b, e = endpoints a b ∧ g.color a b = some color}

/-- Pick a triangle at x, a blue neighbor y, and then a triangle at x or y. -/
abbrev SourceFactors (g : Graph V) (x : V) :=
  Rooted g x × ((y : Neighbors g x .blue) × (Rooted g x ⊕ Rooted g y.val))

/-- Pick a green neighbor, two blue neighbors independently, and an unordered red edge. -/
abbrev TargetFactors (g : Graph V) (x : V) :=
  Neighbors g x .green × Neighbors g x .blue × Neighbors g x .blue × Edges g .red

def assembleSource (p : SourceFactors g x) : Source g x :=
  match p with
  | ⟨⟨(a, b), first⟩, ⟨y, hy⟩, .inl ⟨(c, d), last⟩⟩ =>
      ⟨a, b, y, x, c, d, first, last, hy, Or.inl rfl⟩
  | ⟨⟨(a, b), first⟩, ⟨y, hy⟩, .inr ⟨(c, d), last⟩⟩ =>
      ⟨a, b, y, y, c, d, first, last, hy, Or.inr rfl⟩

noncomputable def factorSource (s : Source g x) : SourceFactors g x := by
  classical
  refine ⟨⟨(s.x1, s.x2), s.first⟩, ⟨s.y, s.blue⟩, ?_⟩
  if h : s.z = x then
    exact .inl ⟨(s.z1, s.z2), by simpa only [h] using s.second⟩
  else
    exact .inr ⟨(s.z1, s.z2), by simpa only [s.anchor.resolve_left h] using s.second⟩

theorem assemble_factor_source (s : Source g x) : assembleSource (factorSource s) = s := by
  classical
  obtain ⟨a, b, y, z, c, d, first, last, blue, anchor⟩ := s
  rcases anchor with rfl | rfl
  · simp [factorSource, assembleSource]
  · have hne : z ≠ x := by intro he; subst z; rw [g.loopless] at blue; contradiction
    simp [factorSource, assembleSource, hne]

theorem factor_assemble_source (p : SourceFactors g x) : factorSource (assembleSource p) = p := by
  classical
  obtain ⟨⟨⟨a, b⟩, first⟩, ⟨y, hy⟩, last⟩ := p
  have hne : y ≠ x := by intro he; subst y; rw [g.loopless] at hy; contradiction
  rcases last with ⟨⟨c, d⟩, last⟩ | ⟨⟨c, d⟩, last⟩ <;> simp [assembleSource, factorSource, hne]

def factorTarget (t : Target g x) : TargetFactors g x :=
  ⟨⟨t.a, t.green⟩, ⟨t.b1, t.blue1⟩, ⟨t.b2, t.blue2⟩, ⟨t.edge, t.red⟩⟩

def assembleTarget (p : TargetFactors g x) : Target g x :=
  ⟨p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val,
    p.1.property, p.2.1.property, p.2.2.1.property, p.2.2.2.property⟩

theorem assemble_factor_target (t : Target g x) : assembleTarget (factorTarget t) = t := rfl

theorem factor_assemble_target (p : TargetFactors g x) : factorTarget (assembleTarget p) = p := rfl

/-- Under finite cardinality, this is the local inequality
`t(x) * ∑_{y blue-adjacent to x} (t(x)+t(y)) ≤ g(x)*b(x)^2*R`.
The theorem proves the underlying injection independently of any counting library. -/
theorem factor_injection (g : Graph V) (x : V) :
    ∃ f : SourceFactors g x → TargetFactors g x, ∀ p q, f p = f q → p = q := by
  refine ⟨fun p => factorTarget (encode (assembleSource p)), ?_⟩
  intro p q h
  have hs := encode_injective (congrArg assembleTarget h)
  exact (factor_assemble_source p).symm.trans ((congrArg factorSource hs).trans (factor_assemble_source q))

end Rainbow.Counting
