import HypergraphJoints.JointFlatChart

namespace HypergraphJoints.Pattern
open PolynomialMethod KKEntropy.Questions.FlatCounts.Jets KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} (C : Configuration K H P L)

private theorem renamed_coeff {d k : ℕ} (θ : Fin k ≃ Fin d) (z : Exponent k) (f : Poly (Fin d) K) :
    coeff z (rename θ.symm f)=coeff (Finsupp.equivMapDomain θ z) f := by
  have eq : Finsupp.equivMapDomain θ.symm (Finsupp.equivMapDomain θ z)=z := by ext i; simp
  nth_rw 1 [←eq]
  rw [Finsupp.equivMapDomain_eq_mapDomain,coeff_rename_mapDomain _ θ.symm.injective]

namespace Configuration
variable {p : P} {T : H.Tuple L} (A : HypergraphJoints.Space K d ≃ᵃ[K] HypergraphJoints.Space K d)
    (origin : A 0=C.point p) (flat : ∀e,C.flat e.1 (T e)=(coordinateFlat K (H.vertices e)).map A.toAffineMap)

include origin flat in
/-- A leading ambient monomial in the joint chart is accepted by each
flat. Extract the transverse monomial first, then use the decreasing
lexicographic rank test on the remaining polynomial on the flat. -/
theorem leading_on_flat (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (f : Poly (Fin d) K)
    (bound : f.totalDegree≤n) (g : Exponent d) (size : g.degree≤n)
    (prior : ∀q,Vanishes (before tag a p g.degree q) (C.point q) f)
    (detected : coeff g (pull A f)≠0)
    (maximal : ∀g' : Exponent d,g'.degree=g.degree → toLex g<toLex g' → coeff g' (pull A f)=0)
    (e : H.Edge) (here : C.sites e.1 (T e)) (base : here.val=p) :
    H.alongPart e g∈lexKept (C.localCoordinates A e) (fun q=>tag q.val) (fun q=>a q.val) here n := by
  classical
  let x := C.localCoordinates (T:=T) A e
  let t (q : C.sites e.1 (T e)) := tag q.val
  let α (q : C.sites e.1 (T e)) := a q.val
  let h := H.transversePart e g
  let b := H.alongPart e g
  let F := rename (H.place e).symm (pull A f)
  let v := before t α here b.degree
  have join : H.joinExponent e h b=g := H.join_parts e g
  have order : (∑i,h i)+b.degree=g.degree := (H.join_degree e h b).symm.trans (congrArg Finsupp.degree join)
  have low : b.degree≤n := by omega
  have earlier (q : C.sites e.1 (T e)) :
      Vanishes (before tag a p g.degree q.val)
        (KKEntropy.Questions.FlatCounts.Jets.coordinates (m:=(H.vertices e).card) 0 (x q)) F := by
    let z := KKEntropy.Questions.FlatCounts.Jets.coordinates (m:=(H.vertices e).card) 0 (x q)
    have py : A (z ∘ (H.place e).symm)=C.point q.val := by
      rw [show z ∘ (H.place e).symm=_ from H.along_coordinates e (x q)]
      exact C.chart_local A flat e q
    have van := (vanishes_pull A (z ∘ (H.place e).symm) (before tag a p g.degree q.val) f).mpr
      (py ▸ prior q.val)
    have rel := (vanishes_rename (H.place e).symm (z ∘ (H.place e).symm) (pull A f) _).mpr van
    simpa only [Equiv.symm_symm,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using rel
  have small : F.totalDegree≤n := (totalDegree_rename_le (H.place e).symm (pull A f)).trans ((degree_pull ..).trans bound)
  let s : KKEntropy.Questions.FlatCounts.Jets.Space K (H.dim e.1) n :=
    ⟨slice h F,fun _ hb=>mem_boundedExponents.mpr ((le_totalDegree hb).trans ((slice_degree h F).trans small))⟩
  have previous (q : C.sites e.1 (T e)) : Vanishes (v q) (x q) s.val := by
    intro c hc
    change eval (x q) (hasse c (slice h F))=0
    rw [eval_hasse_slice]
    apply earlier q
    rw [exponent_degree,←order]
    simp only [v,before,t,α,base] at hc
    unfold before
    split_ifs at hc ⊢ <;> omega
  have x0 : x here=0 := C.local_center A origin e here base
  have atCenter (c : Exponent (H.dim e.1)) :
      eval (x here) (hasse c s.val)=coeff (H.joinExponent e h c) (pull A f) := by
    rw [x0,eval_hasse,shift_zero]
    exact (slice_coeff h c F).trans (renamed_coeff (H.place e) _ _)
  have layer := lexLayer_leading x v here n s previous b (before_self ..).symm
    (by rwa [atCenter,join]) (fun c hc bigger=>by
      rw [atCenter]
      apply maximal
      · rw [H.join_degree,←order]
        rw [show c.degree=b.degree from hc.trans (before_self ..)]
      · exact join ▸ H.join_lex e h bigger)
  exact mem_biUnion.mpr ⟨b.degree,mem_range.mpr (by omega),layer⟩

end Configuration
end
end HypergraphJoints.Pattern
