import EdgeInducibility.LocalMatching
import EdgeInducibility.Blowup

namespace EdgeInducibility.LocalGraph.TopologicalOrder
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {H : LocalGraph V} (O : H.TopologicalOrder)

/-- A common denominator for the strictly increasing exponents below one half. -/
def level (v : V) := O.rank v+1
def degree := 2*((∑ v, O.rank v)+1)+1
def exponent (x : V×Bool) := if x.2=O.forward x.1 then O.level x.1 else O.degree-O.level x.1
def weights (t : ℕ) (x : V×Bool) := t^(O.exponent x)

private theorem level_small (v : V) : 2*O.level v<O.degree := by
  have h := single_le_sum (f:=fun w=>O.rank w) (fun _ _=>Nat.zero_le _) (mem_univ v)
  dsimp [degree,level]; omega

theorem degree_pos : 0<O.degree := by unfold degree; omega

theorem paired_weights (t : ℕ) (v : V) : O.weights t (v,false)*O.weights t (v,true)=t^O.degree := by
  have small := O.level_small v
  unfold weights exponent
  rw [←pow_add]
  congr 1
  cases O.forward v <;> simp <;> omega

theorem cross_degree {u v : V} {i j : Bool} (pos : 0<H.mult (u,i) (v,j)) :
    O.exponent (u,i)+O.exponent (v,j)≤O.degree-1 := by
  have ne : u≠v := by rintro rfl; rw [H.loopless] at pos; omega
  have key (a b : V) (f g : Bool) (ab : O.rank a<O.rank b) (adj : 0<H.mult (a,f) (b,g)) :
      O.exponent (a,f)+O.exponent (b,g)≤O.degree-1 := by
    have diff : O.level a<O.level b := by unfold level; omega
    have small := O.level_small b
    simp only [exponent,O.signs _ _ _ _ ab adj,ite_true]
    split <;> omega
  rcases lt_or_gt_of_ne (fun h=>ne (O.rank.injective h)) with h|h
  · exact key u v i j h pos
  · rw [Nat.add_comm]
    exact key v u j i h (H.symm (u,i) (v,j) ▸ pos)

def verticals (V : Type*) [Fintype V] : Finset (Sym2 (V×Bool)) :=
  univ.image (fun v:V=>s((v,false),(v,true)))

private theorem verticals_card : (verticals V).card=Fintype.card V := by
  have inj : Function.Injective (fun v:V=>s((v,false),(v,true))) := by
    intro v w h
    rcases Sym2.eq_iff.mp h with h|h <;> exact congrArg Prod.fst h.1
  simpa [verticals] using card_image_of_injective (univ:Finset V) inj

private theorem verticals_subset : verticals V⊆H.matched.edgeFinset := by
  rintro e he
  obtain ⟨v,_,rfl⟩ := mem_image.mp he
  exact H.matched.mem_edgeFinset.mpr (Or.inl ⟨rfl,Bool.false_ne_true⟩)

private theorem cross_weight (t : ℕ) (ht : 1≤t) (e : Sym2 (V×Bool))
    (edge : e∈H.matched.edgeFinset) (other : e∉verticals V) :
    edgeWeight (O.weights t) e ≤ t^(O.degree-1) := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨v,i⟩
    rcases y with ⟨u,j⟩
    have h : (v=u ∧ i≠j) ∨ 0<H.mult (v,i) (u,j) := H.matched.mem_edgeFinset.mp edge
    rcases h with ⟨rfl,ne⟩|cross
    · exfalso
      apply other
      apply mem_image.mpr
      refine ⟨v,mem_univ _,?_⟩
      cases i <;> cases j <;> simp_all
    · rw [edgeWeight_mk,weights,weights,←pow_add]
      exact Nat.pow_le_pow_right ht (O.cross_degree cross)

/-- The matching edges contribute exactly n times the common power; every
other base edge has exponent at most one less. -/
theorem edges_between (t : ℕ) (ht : 1≤t) :
    Fintype.card V*t^O.degree ≤ (blowup H.matched (O.weights t)).edgeFinset.card ∧
    (blowup H.matched (O.weights t)).edgeFinset.card ≤
      Fintype.card V*t^O.degree + H.matched.edgeFinset.card*t^(O.degree-1) := by
  rw [blowup_edges]
  have sub := verticals_subset (H:=H)
  have matchSum : ∑e∈verticals V,edgeWeight (O.weights t) e=Fintype.card V*t^O.degree := by
    calc
      _ = ∑ _∈verticals V,t^O.degree := by
        apply sum_congr rfl
        intro e he
        obtain ⟨v,_,rfl⟩ := mem_image.mp he
        exact O.paired_weights t v
      _ = _ := by simp [verticals_card]
  have others : ∑e∈H.matched.edgeFinset\verticals V,edgeWeight (O.weights t) e ≤
      H.matched.edgeFinset.card*t^(O.degree-1) := calc
    _ ≤ ∑ _∈H.matched.edgeFinset\verticals V,t^(O.degree-1) :=
      sum_le_sum (fun e he=>O.cross_weight t ht e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (t^(O.degree-1)) (card_le_card (sdiff_subset (s:=H.matched.edgeFinset) (t:=verticals V)))
  have both := sum_sdiff sub (f:=edgeWeight (O.weights t))
  omega

end
end EdgeInducibility.LocalGraph.TopologicalOrder
