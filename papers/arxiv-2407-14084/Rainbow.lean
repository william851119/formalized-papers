import Std

/-!
# The rainbow triangle injection

Chao and Yu, arXiv:2407.14084v1, Lemma 2.1.
The vertex type is arbitrary. Counting the resulting finite configurations
is a separate step in the paper's proof of Theorem 1.1.
-/

namespace Rainbow

universe u
variable {V : Type u}

inductive Color where
  | red | green | blue
  deriving DecidableEq, Repr

/-- An undirected simple graph with three edge colors. An absent edge has value `none`. -/
structure Graph (V : Type u) where
  color : V → V → Option Color
  symm : ∀ a b, color a b = color b a
  loopless : ∀ a, color a a = none

/-- The first pair is blue, the last pair red, and the outside pair green. -/
def Ordered (g : Graph V) (x y z : V) : Prop :=
  g.color x y = some .blue ∧ g.color y z = some .red ∧ g.color x z = some .green

/-- The six labeled coordinates in the paper's set `S_x`. -/
structure Source (g : Graph V) (x : V) where
  x1 : V
  x2 : V
  y : V
  z : V
  z1 : V
  z2 : V
  first : Ordered g x x1 x2
  second : Ordered g z z1 z2
  blue : g.color x y = some .blue
  anchor : z = x ∨ z = y

/-- Membership predicate of the unordered pair {a,b}. -/
def endpoints (a b : V) : V → Prop := fun v => v = a ∨ v = b

/-- The three labeled vertices and single *unordered* red edge of `T_x`. -/
structure Target (g : Graph V) (x : V) where
  a : V
  b1 : V
  b2 : V
  edge : V → Prop
  green : g.color x a = some .green
  blue1 : g.color x b1 = some .blue
  blue2 : g.color x b2 = some .blue
  red : ∃ p q, edge = endpoints p q ∧ g.color p q = some .red

private theorem same_pair {a b c d : V} (h : endpoints a b = endpoints c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hmem (v : V) : (v = a ∨ v = b) ↔ (v = c ∨ v = d) := Iff.of_eq (congrFun h v)
  have := hmem a
  have := hmem b
  have := hmem c
  have := hmem d
  grind

/-- The three branches in Figures 3, 4 and 5 of §2.3. -/
noncomputable def encode {g : Graph V} {x : V} (s : Source g x) : Target g x := by
  classical
  exact if h : s.z = s.y ∧ Ordered g x s.z1 s.z2 then
    ⟨s.z2, s.z, s.z1, endpoints s.x1 s.x2, h.2.2.2, by simpa only [h.1] using s.blue, h.2.1,
      s.x1, s.x2, rfl, s.first.2.1⟩
  else if h : s.z = s.y ∧ Ordered g x s.z2 s.z1 then
    ⟨s.z1, s.z, s.z2, endpoints s.x1 s.x2, h.2.2.2, by simpa only [h.1] using s.blue, h.2.1,
      s.x1, s.x2, rfl, s.first.2.1⟩
  else
    ⟨s.x2, s.x1, s.y, endpoints s.z1 s.z2, s.first.2.2, s.first.1, s.blue,
      s.z1, s.z2, rfl, s.second.2.1⟩

/-- The color of the output edge between the first two vertices identifies the branch. -/
theorem color_identifies_branch {g : Graph V} {x : V} (s : Source g x) :
    let forward := s.z = s.y ∧ Ordered g x s.z1 s.z2
    let reverse := s.z = s.y ∧ Ordered g x s.z2 s.z1
    let color := g.color (encode s).b1 (encode s).a
    (color = some .green ↔ forward) ∧ (color = some .blue ↔ reverse) ∧
      (color = some .red ↔ ¬ forward ∧ ¬ reverse) := by
  classical
  have hs := s.second
  have hf := s.first
  dsimp only
  unfold encode
  repeat' split
  all_goals dsimp only; grind [Ordered]

private theorem source_ext {g : Graph V} {x : V} {s t : Source g x}
    (h1 : s.x1 = t.x1) (h2 : s.x2 = t.x2) (hy : s.y = t.y)
    (hz : s.z = t.z) (h3 : s.z1 = t.z1) (h4 : s.z2 = t.z2) : s = t := by
  cases s
  cases t
  simp_all

/-- In the third branch the red edge and the blue neighbor recover the second triangle. -/
private theorem recover_last {g : Graph V} {x y z z' p q p' q' : V}
    (h : endpoints p q = endpoints p' q')
    (az : z = x ∨ z = y) (az' : z' = x ∨ z' = y)
    (hz : Ordered g z p q) (hz' : Ordered g z' p' q')
    (nf : ¬ (z = y ∧ Ordered g x p q)) (nr : ¬ (z = y ∧ Ordered g x q p))
    (nf' : ¬ (z' = y ∧ Ordered g x p' q')) (nr' : ¬ (z' = y ∧ Ordered g x q' p')) :
    z = z' ∧ p = p' ∧ q = q' := by
  rcases same_pair h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind [Ordered]

/-- Lemma 2.1, injectivity of the concrete map given in the paper. -/
theorem encode_injective {g : Graph V} {x : V} {s t : Source g x}
    (h : encode s = encode t) : s = t := by
  classical
  have sf := s.first
  have ss := s.second
  have tf := t.first
  have ts := t.second
  have sa := s.anchor
  have ta := t.anchor
  unfold encode at h
  repeat' split at h
  all_goals
    injection h with ha hb hc he
    first
    | have hpair := same_pair he
      apply source_ext <;> grind [Ordered]
    | have hlast := recover_last he sa (by grind) ss ts (by assumption)
          (by assumption) (by grind) (by grind)
      apply source_ext <;> grind

/-- The existential formulation in the statement of Lemma 2.1. -/
theorem key_injection (g : Graph V) (x : V) :
    ∃ f : Source g x → Target g x, ∀ s t, f s = f t → s = t :=
  ⟨encode, fun _ _ h => encode_injective h⟩

end Rainbow
