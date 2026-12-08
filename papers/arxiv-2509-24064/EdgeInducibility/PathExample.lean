import EdgeInducibility.StarExpansion
import EdgeInducibility.CoronaExample
import Mathlib.Data.Fintype.CardEmbedding

namespace EdgeInducibility.StarExpansion
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} {s : ℕ}

private abbrev path := corona (⊤ : SimpleGraph Bool)
private abbrev host (V : Type*) (s : ℕ) := graph (⊤ : SimpleGraph V) s

private theorem path_adj (u v : Bool×Bool) : path.Adj u v ↔
    (u.1=v.1 ∧ u.2≠v.2) ∨ (u.2=true ∧ v.2=true ∧ u.1≠v.1) := by
  change _ ∨ _ ↔ _
  rw [LocalGraph.plain_positive]
  rfl

private def pick (centers : Bool ↪ V) (leaves : Bool → Fin s) (v : Bool×Bool) : V×Option (Fin s) :=
  (centers v.1,if v.2 then none else some (leaves v.1))

private def embed (q : (Bool ↪ V) × (Bool → Fin s)) : path ↪g host V s where
  toFun := pick q.1 q.2
  inj' := by
    rintro ⟨u,a⟩ ⟨v,b⟩ h
    have huv : u=v := q.1.injective (congrArg Prod.fst h)
    subst v
    have := congrArg Prod.snd h
    cases a <;> cases b <;> simp_all [pick]
  map_rel_iff' := by
    rintro ⟨u,a⟩ ⟨v,b⟩
    rw [path_adj]
    cases a <;> cases b <;> simp [pick,host,graph,q.1.injective.eq_iff]

/-- Both vertices of degree two lie in the complete core. -/
private theorem core (f : path ↪g host V s) (b : Bool) : (f (b,true)).2=none := by
  rcases h : f (b,true) with ⟨w,z⟩
  cases z with
  | none => rfl
  | some j =>
    have ad (x : Bool×Bool) (adj : path.Adj (b,true) x) : f x=(w,none) := by
      have a := f.map_rel_iff.mpr adj
      rw [h] at a
      rcases hfx : f x with ⟨v,(_|i)⟩ <;> rw [hfx] at a
      · exact Prod.ext a.symm rfl
      · exact False.elim a
    have eq := f.injective ((ad (b,false) (by simp [path_adj])).trans
      (ad (!b,true) (by cases b <;> simp [path_adj])).symm)
    cases b <;> cases eq

private theorem leaf (f : path ↪g host V s) (b : Bool) : ∃j, f (b,false)=((f (b,true)).1,some j) := by
  have same := f.map_rel_iff.mpr (show path.Adj (b,true) (b,false) by simp [path_adj])
  have opposite : ¬ (host V s).Adj (f (b,false)) (f (!b,true)) := by
    rw [f.map_rel_iff]
    cases b <;> simp [path_adj]
  rcases ha : f (b,true) with ⟨a,u⟩
  rcases hv : f (b,false) with ⟨v,z⟩
  rcases hc : f (!b,true) with ⟨c,w⟩
  have h₁ := core f b
  have h₂ := core f (!b)
  rw [ha] at h₁
  rw [hc] at h₂
  dsimp only at h₁ h₂
  subst u
  subst w
  rw [ha,hv] at same
  rw [hv,hc] at opposite
  cases z with
  | some j => exact ⟨j,Prod.ext same.symm rfl⟩
  | none =>
    have eq : v=c := by simpa [host,graph] using opposite
    subst c
    have bad := f.injective (hv.trans hc.symm)
    cases b <;> cases bad

private theorem embed_bijective : Function.Bijective (embed (V:=V) (s:=s)) := by
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ e
    apply Prod.ext
    · ext u
      exact congrArg (fun f : path ↪g host V s => (f (u,true)).1) e
    · funext u
      exact Option.some.inj (congrArg (fun f : path ↪g host V s => (f (u,false)).2) e)
  · intro f
    let a : Bool ↪ V := ⟨fun b => (f (b,true)).1,by
      intro b c e
      have h := f.injective (show f (b,true)=f (c,true) from Prod.ext e ((core f b).trans (core f c).symm))
      exact congrArg Prod.fst h⟩
    choose j hj using leaf f
    use (a,j)
    apply RelEmbedding.ext
    rintro ⟨b,z⟩
    cases z
    · exact (hj b).symm
    · exact Prod.ext rfl (core f b).symm

/-- Example 3.1. Choose two distinct core vertices in order and a private leaf at each. -/
theorem path_count [Fintype V] (s : ℕ) : labelled path (blowup (corona (⊤ : SimpleGraph V)) (starWeight s))=
    2*(Fintype.card V).choose 2*s^2 := by
  rw [labelled_eq,copies_iso_host path (blowupIso (⊤ : SimpleGraph V) s),←labelled_eq]
  have h := Fintype.card_congr (Equiv.ofBijective _ (embed_bijective (V:=V) (s:=s))).symm
  simpa only [labelled,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_embedding_eq,Nat.descFactorial_eq_factorial_mul_choose,show (2:ℕ).factorial=2 by decide] using h

/-- Example 3.1. An ordered pair of distinct outer edges determines the labelled path. -/
theorem path_upper [Fintype V] (G : SimpleGraph V) : labelled path G ≤ G.edgeFinset.card*(G.edgeFinset.card-1) := by
  have h := (corona_pinch (⊤ : SimpleGraph Bool) G).trans (copies_le_choose _ _)
  rw [labelled_eq,corona_edge_aut]
  have h' : copies path G≤G.edgeFinset.card.choose 2 := by simpa only [G.card_edgeSet,Fintype.card_bool] using h
  have d := Nat.descFactorial_eq_factorial_mul_choose G.edgeFinset.card 2
  simp [Nat.descFactorial,Nat.factorial] at d
  nlinarith

end
end EdgeInducibility.StarExpansion
