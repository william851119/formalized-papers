import BoxDichotomy.PlanarCopies
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {P R P' R' : Type*}

def incidenceCount [Fintype P] [Fintype R] (G : Grid P R) : ℕ :=
  Fintype.card {v:P×R // G.Hit v.1 v.2}

def reindex (G : Grid P R) (l : P' ≃ P) (r : R' ≃ R) : Grid P' R' :=
  ⟨G.point ∘ l,G.start ∘ r,G.stop ∘ r,fun _ _=>G.proper ..⟩

theorem reindex_count [Fintype P] [Fintype R] [Fintype P'] [Fintype R'] (G : Grid P R) (l : P' ≃ P)
    (r : R' ≃ R) : (G.reindex l r).incidenceCount=G.incidenceCount := by
  exact Fintype.card_congr ((l.prodCongr r).subtypeEquiv (by intro _; rfl))

theorem reindex_avoids (G : Grid P R) (l : P' ≃ P) (r : R' ≃ R) {t}
    (free : G.Avoids t) : (G.reindex l r).Avoids t := by
  intro S T sc tc hit
  apply free (S.map l.toEmbedding) (T.map r.toEmbedding) (by simpa using sc) (by simpa using tc)
  rintro _ hs _ ht
  obtain ⟨p,ps,rfl⟩ := mem_map.mp hs
  obtain ⟨q,qt,rfl⟩ := mem_map.mp ht
  exact hit p ps q qt

end Grid
namespace DigitLines

def blockSize (h : ℕ) := (h+1)^(h+1)
def stride (h : ℕ) := 2*blockSize h+1

private theorem points_small {h} (p : Word h) : (grid h).point p false<stride h := by
  have bound := grid_cap p false
  dsimp [stride,blockSize]
  omega

private theorem rectangles_small {h} (s : Line h) : (grid h).stop s false≤stride h := by
  let d := (h+1)^(s.1.val+1)
  change (code (h+1) (anchor s)/d+1)*d ≤ _
  have ineq := Nat.div_mul_le_self (code (h+1) (anchor s)) d
  have clip := code_lt (anchor s)
  have width : d≤(h+1)^(h+1) := Nat.pow_le_pow_right (by omega) s.1.isLt
  rw [Nat.succ_mul]
  dsimp [stride,blockSize]
  omega

private theorem seed_avoids (c h e a : ℕ) :
    ((grid h).replicate (stride h) c e a).Avoids (e+1) := by
  apply Grid.replicate_avoids _ _ points_small rectangles_small
  intro p p' r r' ne hp hp' hq hq'
  exact no_square ne ((hit_grid ..).mp hp) ((hit_grid ..).mp hp') ((hit_grid ..).mp hq) ((hit_grid ..).mp hq')

private theorem seed_count (c h e a : ℕ) :
    c*blockSize h*e^2*(h+1) ≤ ((grid h).replicate (stride h) c e a).incidenceCount := by
  let D := (grid h).replicate (stride h) c e a
  let send (z : Fin c × Word h × Fin e × Fin e × Fin (h+1)) :
      {v : Grid.Labels c (Word h) e a × Grid.Labels c (Line h) e a // D.Hit v.1 v.2} :=
    ⟨(.inl (z.1,z.2.1,z.2.2.1),.inl (z.1,lineThrough z.2.1 z.2.2.2.2,z.2.2.2.1)),
      (Grid.replicate_iff _ _ points_small rectangles_small _ _).mpr
        ⟨_,_,_,_,_,rfl,rfl,(hit_grid ..).mpr ((hit_iff ..).mpr rfl)⟩⟩
  have inj : Function.Injective send := by
    rintro ⟨i,w,j,k,t⟩ ⟨i',w',j',k',t'⟩ eq
    have pair := congrArg Subtype.val eq
    obtain ⟨p,s⟩ := Prod.mk.inj pair
    cases Sum.inl.inj p
    have tEq := congrArg (fun x : Fin c × Line h × Fin e=>x.2.1.1) (Sum.inl.inj s)
    have kEq := congrArg (fun x : Fin c × Line h × Fin e=>x.2.2) (Sum.inl.inj s)
    cases tEq; cases kEq
    rfl
  have count := Fintype.card_le_of_injective send inj
  change _≤ Fintype.card _
  convert count using 1
  simp only [Fintype.card_prod,Fintype.card_fin,word_card]
  unfold blockSize
  ring

/-- All sizes are attained by translated disjoint blocks, followed by isolated
padding. Each of the two parts has exactly n labelled vertices. -/
theorem finite_planar (n h e : ℕ) : ∃ G : Grid (Fin n) (Fin n), G.Avoids (e+1) ∧
    n/(blockSize h*e)*blockSize h*e^2*(h+1) ≤ G.incidenceCount := by
  let c := n/(blockSize h*e)
  let a := n%(blockSize h*e)
  let G := (grid h).replicate (stride h) c e a
  have sz (V : Type) [Fintype V] (card : Fintype.card V=blockSize h) :
      Fintype.card (Grid.Labels c V e a)=n := by
    simp only [Grid.Labels,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card,c,a]
    rw [Nat.mul_comm (n/(blockSize h*e)),Nat.add_comm,Nat.mod_add_div]
  let l := (Fintype.equivFinOfCardEq (sz _ (word_card h))).symm
  let r := (Fintype.equivFinOfCardEq (sz _ (line_card h))).symm
  refine ⟨G.reindex l r,G.reindex_avoids l r (seed_avoids c h e a),?_⟩
  rw [Grid.reindex_count]
  exact seed_count ..

end DigitLines
end
end BoxDichotomy
