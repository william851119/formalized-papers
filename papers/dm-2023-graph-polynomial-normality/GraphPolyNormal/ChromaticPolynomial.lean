import GraphPolyNormal.ChromaticContraction
import GraphPolyNormal.Signs
import Mathlib.Algebra.Polynomial.Roots

namespace GraphPolyNormal.Chromatic
open SimpleGraph Polynomial Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

structure Data (P : ℝ[X]) : Prop where
  coloring : ∀ q : ℕ,P.eval (q:ℝ)=Fintype.card (G.Coloring (Fin q))
  monic : P.Monic
  degree : P.natDegree=Fintype.card V
  next : P.nextCoeff= -((Nat.card G.edgeSet):ℝ)
  natural : ∀ k,∃ a:ℕ,(-1:ℝ)^(Fintype.card V+k)*P.coeff k=a
  below : ∀k,k<Nat.card G.ConnectedComponent→P.coeff k=0
  first : P.coeff (Nat.card G.ConnectedComponent)≠0

private theorem bot_data : Data (⊥ : SimpleGraph V) (X^(Fintype.card V)) := by
  have cc : Nat.card (⊥:SimpleGraph V).ConnectedComponent=Fintype.card V := by
    rw [←Nat.card_eq_fintype_card]
    apply Eq.symm; apply Nat.card_congr
    apply Equiv.ofBijective ((⊥:SimpleGraph V).connectedComponentMk)
    exact ⟨fun _ _ h=>reachable_bot.mp (ConnectedComponent.exact h),Quot.exists_rep⟩
  refine ⟨?_,monic_X_pow _,natDegree_X_pow _,?_,?_,?_,?_⟩
  · intro q
    let equiv : (⊥:SimpleGraph V).Coloring (Fin q) ≃ (V→Fin q) :=
      ⟨fun a=>a,fun f=>Coloring.mk f (by simp),fun _=>rfl,fun _=>rfl⟩
    simp [Fintype.card_congr equiv]
  · have ec : Nat.card (⊥:SimpleGraph V).edgeSet = 0 := by
      rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,SimpleGraph.edgeFinset_bot]; rfl
    rw [ec,Nat.cast_zero,neg_zero]
    by_cases h:Fintype.card V=0
    · simp [h,nextCoeff]
    · rw [nextCoeff_of_natDegree_pos (by simp [Nat.pos_of_ne_zero h]),natDegree_X_pow,coeff_X_pow]
      simp [show Fintype.card V-1≠Fintype.card V by omega]
  · intro k; by_cases h:Fintype.card V=k
    · refine ⟨1,?_⟩; rw [h,coeff_X_pow,if_pos rfl,←two_mul,pow_mul]; norm_num
    · exact ⟨0,by simp [coeff_X_pow,Ne.symm h]⟩
  · intro k hk; rw [cc] at hk
    simp [coeff_X_pow,Nat.ne_of_lt hk]
  · simp [cc]

theorem card_rest (v : V) : Fintype.card (Rest v)+1=Fintype.card V := by
  have h := Fintype.card_subtype_compl (fun x:V=>x=v)
  simp only [Fintype.card_subtype_eq] at h
  have pos : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change Fintype.card {x:V // ¬x=v}+1=_
  omega

private theorem deletion_card {u v : V} (e : G.Adj u v) :
    (Nat.card (deleted G u v).edgeSet)+1=(Nat.card G.edgeSet) := by
  have h : s(u,v)∈G.edgeFinset := mem_edgeFinset.mpr e
  have eq : (deleted G u v).edgeFinset=G.edgeFinset.erase s(u,v) := by
    ext x
    simp [deleted,edgeSet_deleteEdges,mem_edgeFinset,Finset.mem_erase,and_comm]
  simp only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet]
  rw [eq,card_erase_add_one h]

private theorem combine {u v : V} (e : G.Adj u v) {P Q : ℝ[X]} (del : Data (deleted G u v) P)
    (con : Data (contracted G e) Q) : Data G (P-Q) := by
  have sz := card_rest v
  have size : Q.natDegree+1=P.natDegree := by rw [con.degree,del.degree]; exact sz
  have lt : Q.degree<P.degree := (natDegree_lt_natDegree_iff con.monic.ne_zero).mp (by omega)
  have deg : (P-Q).natDegree=P.natDegree := natDegree_sub_eq_left_of_natDegree_lt (by omega)
  have cc := contracted_components G e
  have add (k) : (-1:ℝ)^(Fintype.card V+k)*(P-Q).coeff k =
      (-1:ℝ)^(Fintype.card V+k)*P.coeff k+(-1:ℝ)^(Fintype.card (Rest v)+k)*Q.coeff k := by
    rw [coeff_sub,show Fintype.card V+k=(Fintype.card (Rest v)+k)+1 by omega,pow_succ]; ring
  refine ⟨?_,?_,deg.trans del.degree,?_,?_,?_,?_⟩
  · intro q; rw [eval_sub,del.coloring,con.coloring,coloring_count G e,Nat.cast_add]; ring
  · change (P-Q).leadingCoeff=1
    rw [leadingCoeff_sub_of_degree_lt lt]; exact del.monic.leadingCoeff
  · have hp : 0<P.natDegree := by omega
    have ep := deletion_card G e
    have ep' : ((Nat.card (deleted G u v).edgeSet):ℝ)+1=(Nat.card G.edgeSet) := by exact_mod_cast ep
    rw [nextCoeff_of_natDegree_pos (deg.symm ▸ hp),deg,coeff_sub,←nextCoeff_of_natDegree_pos hp,
      del.next,show P.natDegree-1=Q.natDegree by omega,con.monic.coeff_natDegree]
    linarith
  · intro k; obtain ⟨a,ha⟩:=del.natural k; obtain ⟨b,hb⟩:=con.natural k
    exact ⟨a+b,by rw [add,ha,hb,Nat.cast_add]⟩
  · intro k hk
    rw [coeff_sub,del.below k (hk.trans_le (deletion_components (G:=G) (u:=u) (v:=v))),
      con.below k (cc ▸ hk),sub_self]
  · let c := Nat.card G.ConnectedComponent
    obtain ⟨a,ha⟩:=del.natural c; obtain ⟨b,hb⟩:=con.natural c
    have live : Q.coeff c≠0 := by simpa only [c,←cc] using con.first
    have bp : 0<(b:ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (hb ▸ (mul_ne_zero (by positivity) live)).symm
    intro zero
    have eq := add c
    change (P-Q).coeff c=0 at zero
    rw [zero,mul_zero,ha,hb] at eq
    linarith [Nat.cast_nonneg (α:=ℝ) a]

private theorem existence (d n : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V=d → (Nat.card G.edgeSet)=n → ∃P,Data G P := by
  induction d using Nat.strong_induction_on generalizing n with
  | h d smaller =>
    induction n using Nat.strong_induction_on with
    | h n fewer =>
      intro V _ _ G card ec
      by_cases bot:G=⊥
      · subst G; exact ⟨_,bot_data⟩
      obtain ⟨u,v,adj⟩ : ∃u v,G.Adj u v := by contrapose! bot; ext; simp [bot]
      have lo := deletion_card G adj
      obtain ⟨P,del⟩:=fewer _ (by omega : (Nat.card (deleted G u v).edgeSet)<n) V (deleted G u v) card rfl
      have hlt := card_rest v
      obtain ⟨Q,con⟩:=smaller _ (by omega : Fintype.card (Rest v)<d) _ (Rest v) (contracted G adj) rfl rfl
      exact ⟨P-Q,combine G adj del con⟩

def polynomial : ℝ[X] := (existence _ _ V G rfl rfl).choose

theorem polynomial_data : Data G (polynomial G) := (existence _ _ V G rfl rfl).choose_spec

theorem coloring_evaluation (q : ℕ) : (polynomial G).eval (q:ℝ) = Fintype.card (G.Coloring (Fin q)) :=
  (polynomial_data G).coloring q

theorem zero_multiplicity : (polynomial G).rootMultiplicity 0=Nat.card G.ConnectedComponent := by
  let h := polynomial_data G
  rw [rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm (natTrailingDegree_le_of_ne_zero h.first)
  by_contra! lo
  exact (trailingCoeff_nonzero_iff_nonzero.mpr h.monic.ne_zero) (h.below _ lo)

end
end GraphPolyNormal.Chromatic
