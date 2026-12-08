import ColorfulKK.Resampling
import EntropyTuran.Tents.Faces

namespace ColorfulKK.Clique
open CliquePowers CliquePowers.Entropy EntropyTuran.Tents Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r d k : ℕ} (G : Graph V r)

abbrev Tuple (V : Type*) (k : ℕ) := Fin k → V

def rest (i : Fin k) (x : Tuple V k) (j : (univ.erase i : Finset (Fin k))) := x j.val

def shade (i j : Fin k) (x : Tuple V k) := G.color (x j) (x i)

def vertexResample (P : Law (Tuple V k)) (i : Fin k) :=
  resample P (rest i) (fun x => x i)

def colorResample (P : Law (Tuple V k)) (i j : Fin k) :=
  resample P (fun x => (rest i x, shade G i j x)) (fun x => x i)

/-- All positive tuples are ordered properly colored cliques. -/
structure Supported (P : Law (Tuple V k)) : Prop where
  colored : ∀ x, 0 < P.mass x → ∀ i j, i ≠ j → (G.color (x i) (x j)).isSome = true
  proper : ∀ x, 0 < P.mass x → ∀ j i l, j ≠ i → j ≠ l → i ≠ l →
    G.color (x j) (x i) ≠ G.color (x j) (x l)

theorem coordinates_supported [DecidableEq V] (P : Law (G.Sample d)) (f : Fin k ↪ Fin d) :
    Supported G (coordinates P f) := by
  constructor
  · intro x hx i j ij
    obtain ⟨a, rfl, _⟩ := (push_mass_pos_iff P _ x).mp hx
    exact G.colored a (f.injective.ne ij)
  · intro x hx j i l ji jl il
    obtain ⟨a, rfl, _⟩ := (push_mass_pos_iff P _ x).mp hx
    exact G.proper_at a (f.injective.ne ji) (f.injective.ne jl) (f.injective.ne il)

omit [Fintype V] in
theorem rest_eq_at {i j : Fin k} (ji : j ≠ i) {x y : Tuple V k}
    (h : rest i x = rest i y) : x j = y j :=
  congrFun h ⟨j, mem_erase.mpr ⟨ji, mem_univ _⟩⟩

omit [Fintype V] in
theorem rest_vertex_injective (i : Fin k) :
    Function.Injective (fun x : Tuple V k => (rest i x, x i)) := by
  intro x y h
  funext j
  by_cases ji : j = i
  · subst j; exact congrArg Prod.snd h
  · exact rest_eq_at ji (congrArg Prod.fst h)

theorem color_support_subset (P : Law (Tuple V k)) (i j : Fin k) (x : Tuple V k) (v : V)
    (hz : 0 < (colorResample G P i j).mass (x,v)) :
    0 < (vertexResample P i).mass (x,v) := by
  obtain ⟨hx,y,hy,e,ev⟩ := (resample_pos_iff ..).mp hz
  exact (resample_pos_iff ..).mpr ⟨hx,y,hy,congrArg Prod.fst e,ev⟩

/-- Claim 5.5. Keeping the color at j while resampling i precludes inserting
the same vertex at a third position of a proper clique. -/
theorem claim5_5 {P : Law (Tuple V k)} (hP : Supported G P) {i j l : Fin k}
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (x : Tuple V k) (v : V)
    (hz : 0 < (colorResample G P i j).mass (x,v)) :
    ¬ 0 < (vertexResample P l).mass (x,v) := by
  obtain ⟨_,a,_,e,ea⟩ := (resample_pos_iff ..).mp hz
  intro hy
  obtain ⟨_,b,hb,h,eb⟩ := (resample_pos_iff ..).mp hy
  have hc : G.color (x j) (x i) = G.color (a j) (a i) := congrArg Prod.snd e
  rw [←rest_eq_at ij.symm (congrArg Prod.fst e), ea] at hc
  rw [rest_eq_at jl h, rest_eq_at il h, ←eb] at hc
  exact hP.proper b hb j i l ij.symm jl il hc

end
end ColorfulKK.Clique
