import GraphPolyNormal.GraphApplications

namespace GraphPolyNormal.Chromatic
open SimpleGraph Polynomial Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

abbrev remove (v : V) := G.induce {x | x≠v}

def Simplicial (v : V) : Prop := ∀ ⦃a b : V⦄,G.Adj v a→G.Adj v b→a≠b→G.Adj a b

/-- The color at a deleted vertex avoids precisely the colors on its neighbors. -/
def permitted (v : V) {q : ℕ} (f : (remove G v).Coloring (Fin q)) : Finset (Fin q) :=
  ((G.neighborFinset v).attach.image (fun x=>f ⟨x.val,((G.mem_neighborFinset _ _).mp x.prop).ne'⟩))ᶜ

omit [DecidableEq V] in
private theorem mem_permitted (v : V) {q : ℕ} (f : (remove G v).Coloring (Fin q)) (c : Fin q) :
    c∈permitted G v f ↔ ∀x : Rest v,G.Adj v x.val→c≠f x := by
  simp only [permitted,mem_compl,mem_image,mem_attach,true_and,not_exists]
  constructor
  · intro h x e eq; exact h ⟨x.val,(G.mem_neighborFinset _ _).mpr e⟩ eq.symm
  · intro h x eq; exact h ⟨x.val,((G.mem_neighborFinset _ _).mp x.prop).ne'⟩ ((G.mem_neighborFinset _ _).mp x.prop) eq.symm

private theorem permitted_card (v : V) (simplicial : Simplicial G v) {q : ℕ}
    (f : (remove G v).Coloring (Fin q)) : (permitted G v f).card=q-G.degree v := by
  rw [permitted,card_compl,card_image_of_injective]
  · simp
  · intro a b eq
    by_contra different
    apply f.valid (show (remove G v).Adj ⟨a.val,((G.mem_neighborFinset _ _).mp a.prop).ne'⟩ ⟨b.val,((G.mem_neighborFinset _ _).mp b.prop).ne'⟩ from simplicial ((G.mem_neighborFinset _ _).mp a.prop)
      ((G.mem_neighborFinset _ _).mp b.prop) (fun h=>different (Subtype.ext h)))
    exact eq

private def colorChoice (v : V) (q : ℕ) : G.Coloring (Fin q) ≃
    (f : (remove G v).Coloring (Fin q)) × ↥(permitted G v f) := by
  let cut (f : G.Coloring (Fin q)) : (remove G v).Coloring (Fin q) :=
    Coloring.mk (fun x=>f x.val) (fun e=>f.valid e)
  let restore (f : (remove G v).Coloring (Fin q)) (c : Fin q) (x : V) :=
    if h : x=v then c else f ⟨x,h⟩
  let put (a : (f : (remove G v).Coloring (Fin q)) × ↥(permitted G v f)) : G.Coloring (Fin q) :=
    Coloring.mk (restore a.1 a.2.val) (by
      intro x y e
      by_cases hx:x=v
      · subst x; simpa [restore,e.ne'] using (mem_permitted G v a.1 _).mp a.2.prop ⟨y,e.ne'⟩ e
      · by_cases hy:y=v
        · subst y; simpa [restore,hx] using Ne.symm ((mem_permitted G v a.1 _).mp a.2.prop ⟨x,hx⟩ e.symm)
        · simpa [restore,hx,hy] using a.1.valid (show (remove G v).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e))
  refine ⟨fun f=>⟨cut f,⟨f v,(mem_permitted G v (cut f) _).mpr (fun _ h=>f.valid h)⟩⟩,put,?_,?_⟩
  · intro f; apply DFunLike.ext; intro x
    change restore (cut f) (f v) x=f x
    by_cases h:x=v
    · simp [restore,h]
    · simp only [restore,dif_neg h]; rfl
  · rintro ⟨f,c⟩
    have eq : cut (put ⟨f,c⟩)=f := by
      apply DFunLike.ext; intro x
      change restore f c.val x.val=f x
      simp only [restore,dif_neg (show x.val≠v from x.prop)]
    apply Sigma.ext eq
    apply (Subtype.heq_iff_coe_eq (by
      change ∀x:Fin q,x∈permitted G v (cut (put ⟨f,c⟩)) ↔ x∈permitted G v f
      rw [eq]; simp)).mpr
    change restore f c.val v=c.val
    simp [restore]

theorem simplicial_factor (v : V) (hv : Simplicial G v) :
    polynomial G=(X-C (G.degree v :ℝ))*polynomial (remove G v) := by
  apply eq_of_infinite_eval_eq
  have inf : (Set.range (fun i : ℕ=>(i+G.degree v:ℝ))).Infinite :=
    Set.infinite_range_of_injective (by intro x y e; exact_mod_cast (add_right_cancel e : (x:ℝ)=y))
  apply inf.mono
  rintro _ ⟨i,rfl⟩
  let q := i+G.degree v
  change (polynomial G).eval ((i:ℝ)+G.degree v) = ((X-C (G.degree v:ℝ))*polynomial (remove G v)).eval ((i:ℝ)+G.degree v)
  rw [←Nat.cast_add,show i+G.degree v=q from rfl,coloring_evaluation,eval_mul,eval_sub,eval_X,eval_C,coloring_evaluation]
  have eq := Fintype.card_congr (colorChoice G v q)
  simp only [Fintype.card_sigma,Fintype.card_coe,permitted_card G v hv,sum_const,card_univ,smul_eq_mul] at eq
  have le : G.degree v≤q := Nat.le_add_left ..
  rw [eq,Nat.cast_mul,Nat.cast_sub le,mul_comm]

/-- Every nonempty induced subgraph has a simplicial vertex. This form of
the perfect elimination property avoids choosing an order in advance. -/
def HasElimination : Prop := ∀ S : Finset V,S.Nonempty→∃v∈S,∀a∈S,∀b∈S,
  G.Adj v a→G.Adj v b→a≠b→G.Adj a b

omit [Fintype V] [DecidableEq V] in
private theorem elimination_remove (h : HasElimination G) (v : V) : HasElimination (remove G v) := by
  intro S ne
  let emb : Rest v ↪ V := Function.Embedding.subtype _
  obtain ⟨x,hx,h⟩ := h (S.map emb) ne.map
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  exact ⟨a,ha,fun b hb c hc eb ec different=>h b (mem_map_of_mem _ hb) c (mem_map_of_mem _ hc)
    eb ec (fun eq=>different (Subtype.ext eq))⟩

theorem elimination_splits (h : HasElimination G) : (polynomial G).Splits := by
  generalize eq : Fintype.card V=d
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih=>
    by_cases ne:Nonempty V
    · obtain ⟨v,_,simplicial⟩ := h univ ⟨Classical.choice ne,mem_univ _⟩
      have hv : Simplicial G v := fun a b ea eb hn=>simplicial a (mem_univ _) b (mem_univ _) ea eb hn
      rw [simplicial_factor G v hv]
      apply (Splits.X_sub_C _).mul
      have sz:=card_rest v
      exact ih _ (by omega : Fintype.card (Rest v)<d) (remove G v) (elimination_remove G h v) rfl
    · haveI : IsEmpty V := not_nonempty_iff.mp ne
      apply Splits.of_natDegree_le_one
      rw [(polynomial_data G).degree]; simp

end
end GraphPolyNormal.Chromatic
