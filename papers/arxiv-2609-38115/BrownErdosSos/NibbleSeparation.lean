import BrownErdosSos.NibbleIncidence

namespace BrownErdosSos.Nibble
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X I : Type*}
private abbrev pt (x : X) : X ⊕ I := .inl x
private abbrev fac (i : I) : X ⊕ I := .inr i
private abbrev link (x : X) (i : I) : Sym2 (X ⊕ I) := s(pt x,fac i)

private def Route (H : Factors X I) (e : Sym2 (X ⊕ I)) (a b : X ⊕ I) (n : ℕ) :=
  ∃ w : H.incidence.Walk a b, w.length≤n ∧ e∉w.edges

private theorem Route.mono {H : Factors X I} {e a b n m} (h : Route H e a b n) (le : n≤m) :
    Route H e a b m := by obtain ⟨w,l,v⟩ := h; exact ⟨w,l.trans le,v⟩
private theorem Route.stay (H : Factors X I) (e) (a) : Route H e a a 0 := ⟨.nil,by simp,by simp⟩
private theorem Route.edge {H : Factors X I} {e a b} (h : H.incidence.Adj a b) (ne : e≠s(a,b)) :
    Route H e a b 1 := ⟨h.toWalk,by simp,by simpa using ne⟩
private theorem Route.rev {H : Factors X I} {e a b n} (h : Route H e a b n) : Route H e b a n := by
  obtain ⟨w,l,v⟩ := h
  exact ⟨w.reverse,by simpa using l,by simpa using v⟩
private theorem Route.join {H : Factors X I} {e a b c n m} (h : Route H e a b n) (g : Route H e b c m) :
    Route H e a c (n+m) := by
  obtain ⟨w,l,v⟩ := h; obtain ⟨u,k,t⟩ := g
  exact ⟨w.append u,by simpa using Nat.add_le_add l k,by simp [v,t]⟩

private theorem no_detour {H : Factors X I} {x : X} {i : I} {n L : ℕ}
    (hi : H.incidence.Adj (pt x) (fac i)) (g : H.NoShortCycle L)
    (h : Route H (link x i) (pt x) (fac i) n) (cap : n+1≤L) : False := by
  obtain ⟨w,len,absent⟩ := h
  have cyc := w.toPath.cons_isCycle hi.symm (by
    rw [Sym2.eq_swap]; exact fun hit=>absent (w.edges_toPath_subset_edges hit))
  have gt := g _ _ cyc
  have b := w.length_bypass_le_length
  change L < w.bypass.length+1 at gt
  omega

private theorem ball_route (H K : Factors X I) (e : Sym2 (X ⊕ I))
    (ok : ∀ i∈K.factors,∀ x∈K.scope i,H.incidence.Adj (pt x) (fac i) ∧ e≠link x i)
    (q : ℕ) (U : Finset X) {z : X} (hz : z∈K.ball q U) :
    ∃ x∈U,Route H e (pt x) (pt z) (2*q) := by
  induction q generalizing U with
  | zero => exact ⟨z,hz,Route.stay ..⟩
  | succ q ih =>
    obtain ⟨y,hy,route⟩ := ih (K.halo U) hz
    rcases mem_union.mp hy with init|halo
    · exact ⟨y,init,route.mono (by omega)⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp halo
    obtain ⟨active,meet⟩ := mem_filter.mp hi
    obtain ⟨x,hx,atx⟩ := Finset.not_disjoint_iff.mp meet
    obtain ⟨a,ne⟩ := ok i active x atx
    obtain ⟨b,nb⟩ := ok i active y hit
    exact ⟨x,hx,(((Route.edge a ne).join (Route.edge b nb).rev).join route).mono (by omega)⟩

private theorem link_ne {x y : X} {i j : I} (h : x≠y ∨ i≠j) : link x i≠link y j := by
  intro eq
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,_⟩
  · exact h.elim (fun n=>n (Sum.inl.inj a)) (fun n=>n (Sum.inr.inj b))
  · cases a

theorem Factors.separated_of_girth (H : Factors X I) {T : ℕ}
    (sup : ∀i∈H.factors,H.scope i⊆H.edges) (g : H.NoShortCycle (4*T+8)) : H.separated T := by
  intro r hr q hq
  have adj {i : I} (hi : i∈H.factors) {x : X} (hx : x∈H.scope i) :
      H.incidence.Adj (pt x) (fac i) := ⟨sup i hi hx,hi,hx⟩
  constructor
  · intro i ai j aj ne
    obtain ⟨hi,hri⟩ := mem_filter.mp ai
    obtain ⟨hj,hrj⟩ := mem_filter.mp aj
    have ok (l : I) (hl : l∈(H.cut r).factors) (x : X) (hx : x∈(H.cut r).scope l) :
        H.incidence.Adj (pt x) (fac l) ∧ link r i≠link x l :=
      ⟨adj (mem_filter.mp hl).1 (mem_erase.mp hx).2,link_ne (Or.inl (mem_erase.mp hx).1.symm)⟩
    rw [Finset.disjoint_left]
    intro z za zb
    obtain ⟨a,ha,ap⟩ := ball_route H (H.cut r) _ ok q _ za
    obtain ⟨b,hb,bp⟩ := ball_route H (H.cut r) _ ok q _ zb
    have rj := Route.edge (adj hj hrj) (link_ne (Or.inr ne) : link r i≠link r j)
    have bj := Route.edge (adj hj (mem_erase.mp hb).2) (link_ne (.inr ne) : link r i≠link b j)
    have ai' := Route.edge (adj hi (mem_erase.mp ha).2) (link_ne (.inl (mem_erase.mp ha).1.symm) : link r i≠link a i)
    exact no_detour (adj hi hri) g ((((rj.join bj.rev).join bp).join ap.rev).join ai') (by omega)
  · intro i inc mode
    obtain ⟨hi,root⟩ := mem_filter.mp inc
    have skip {l : I} (hl : l∈(H.cut r).factors) : i≠l := by
      rintro rfl
      exact (mem_filter.mp hl).2.elim (fun x=>by simp_all) (fun x=>x root)
    constructor
    · intro x hx y hy ne
      rw [Finset.disjoint_left]
      intro z za zb
      have ok (l : I) (hl : l∈(H.cut r).factors) (w : X) (hw : w∈(H.cut r).scope l) :
          H.incidence.Adj (pt w) (fac l) ∧ link x i≠link w l :=
        ⟨adj (mem_filter.mp hl).1 (mem_erase.mp hw).2,link_ne (.inr (skip hl))⟩
      obtain ⟨a,ha,ap⟩ := ball_route H (H.cut r) _ ok q _ za
      obtain ⟨b,hb,bp⟩ := ball_route H (H.cut r) _ ok q _ zb
      obtain rfl := mem_singleton.mp ha
      obtain rfl := mem_singleton.mp hb
      have yi := Route.edge (adj hi (mem_erase.mp hy).2) (link_ne (.inl ne) : link a i≠link b i)
      exact no_detour (adj hi (mem_erase.mp hx).2) g ((ap.join bp.rev).join yi) (by omega)
    · intro x hx reached
      have ok (l : I) (hl : l∈(H.drop i).factors) (w : X) (hw : w∈(H.drop i).scope l) :
          H.incidence.Adj (pt w) (fac l) ∧ link x i≠link w l :=
        ⟨adj (mem_erase.mp hl).2 hw,link_ne (.inr (mem_erase.mp hl).1.symm)⟩
      obtain ⟨a,ha,ap⟩ := ball_route H (H.drop i) _ ok q _ reached
      obtain rfl := mem_singleton.mp ha
      have ri := Route.edge (adj hi root) (link_ne (.inl (mem_erase.mp hx).1) : link a i≠link r i)
      exact no_detour (adj hi (mem_erase.mp hx).2) g (ap.join ri) (by omega)

end
end BrownErdosSos.Nibble
