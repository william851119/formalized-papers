import BrownErdosSos.DiamondSeparation
import Mathlib.Data.Finset.Prod

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {P : Run V} {H : Graph V} {t d k : ℕ}

def candidates (P : Run V) (t : ℕ) : Graph V :=
  ((vertices P.main).powersetCard t).filter (Candidate P t)

theorem mem_candidates {q : Finset V} : q∈candidates P t ↔ Candidate P t q := by
  exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h.inside,h.size⟩,h⟩⟩

theorem Legal.last_geometry (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    P.last.card=d+t ∧ d+t≤(vertices P.prior).card ∧ (P.last∩vertices P.prior).card=t := by
  cases h with
  | @root a b ha hb ne meet => simpa [Run.last,Run.prior,un a ha,un b hb] using meet
  | @step B e f old ext =>
    obtain ⟨q,_,cq,_,_,qe,_⟩ := step_meets old ext un hk free clean
    have eq : e∩vertices B.main=q := by
      apply Subset.antisymm
      · rw [← qe]; exact inter_subset_inter_left (vertices_mono B.main_sub)
      · exact subset_inter (qe ▸ inter_subset_left) cq.inside
    have pos := old.sizes.1
    obtain ⟨a,am⟩ := card_pos.mp (show 0<B.main.card by omega)
    have cap := card_le_card (edge_subset_vertices am)
    rw [un _ (old.inside (B.main_sub am))] at cap
    exact ⟨un e ext.main_mem,cap,eq ▸ cq.size⟩

/-- The displayed candidate count from the proof following Claim 2.8. -/
theorem candidate_count (ht : 2≤t) (sz : P.last.card=d+t)
    (prior : d+t≤(vertices P.prior).card) (meet : (P.last∩vertices P.prior).card=t) :
    d*d*t.choose (t-2)≤(candidates P t).card := by
  let O := vertices P.prior
  let e := P.last
  let domain := (e\O) ×ˢ ((O\e) ×ˢ ((e∩O).powersetCard (t-2)))
  let mark (u : V×V×Finset V) := insert u.1 (insert u.2.1 u.2.2)
  have info {x y S} (h : (x,y,S)∈domain) :
      x∈e ∧ x∉O ∧ y∈O ∧ y∉e ∧ S⊆e∩O ∧ S.card=t-2 := by
    simpa [domain,and_assoc] using h
  have mp : Set.MapsTo mark domain (candidates P t) := by
    rintro ⟨x,y,S⟩ h
    obtain ⟨xe,xo,yo,ye,ss,sc⟩ := info h
    have xy : x≠y := fun eq=>xo (eq ▸ yo)
    have xs : x∉S := fun v=>xo (mem_inter.mp (ss v)).2
    have ys : y∉S := fun v=>ye (mem_inter.mp (ss v)).1
    apply mem_candidates.mpr
    refine ⟨?_,?_,⟨x,mem_inter.mpr ⟨mem_insert_self ..,mem_sdiff.mpr ⟨xe,xo⟩⟩⟩,
      ⟨y,mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self ..),mem_sdiff.mpr ⟨yo,ye⟩⟩⟩⟩
    · dsimp [mark]; rw [card_insert_of_notMem (by simp [xy,xs]),card_insert_of_notMem ys,sc]; omega
    · rw [Run.main_eq,vertices_insert]
      exact insert_subset (mem_union_left _ xe) (insert_subset (mem_union_right _ yo)
        ((ss.trans inter_subset_left).trans subset_union_left))
  have inj : Set.InjOn mark domain := by
    rintro ⟨x,y,S⟩ h₁ ⟨u,v,T⟩ h₂ eq
    obtain ⟨xe,xo,yo,ye,sS,_⟩ := info h₁
    obtain ⟨ue,uo,vo,ve,sT,_⟩ := info h₂
    change insert x (insert y S)=insert u (insert v T) at eq
    have xu : x=u := by
      have h : x∈insert u (insert v T) := eq ▸ mem_insert_self ..
      rcases mem_insert.mp h with q|q
      · exact q
      rcases mem_insert.mp q with rfl|q
      · exact (xo vo).elim
      · exact (xo (mem_inter.mp (sT q)).2).elim
    subst u
    have yv : y=v := by
      have h : y∈insert x (insert v T) := eq ▸ mem_insert_of_mem (mem_insert_self ..)
      rcases mem_insert.mp h with rfl|q
      · exact (ye xe).elim
      rcases mem_insert.mp q with q|q
      · exact q
      · exact (ye (mem_inter.mp (sT q)).1).elim
    subst v
    suffices S=T by rw [this]
    have xs : x∉S := fun h=>xo (mem_inter.mp (sS h)).2
    have xt : x∉T := fun h=>xo (mem_inter.mp (sT h)).2
    have ys : y∉S := fun h=>ye (mem_inter.mp (sS h)).1
    have yt : y∉T := fun h=>ye (mem_inter.mp (sT h)).1
    have xy : x≠y := fun h=>xo (h ▸ yo)
    simpa [xy,xs,xt,ys,yt] using congrArg (fun U : Finset V=>(U.erase x).erase y) eq
  have bound := card_le_card_of_injOn mark mp inj
  have left := card_sdiff_add_card_inter e O
  have right := card_sdiff_add_card_inter O e
  change (e∩O).card=t at meet
  change e.card=d+t at sz
  change d+t≤O.card at prior
  rw [inter_comm O e,meet] at right
  have szL : (e\O).card=d := by omega
  have szR : d≤(O\e).card := by omega
  simp only [domain,card_product,card_powersetCard,meet,szL] at bound
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d szR)).trans ((Nat.mul_assoc ..) ▸ bound)

theorem three_candidates (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k) (ht : 2≤t)
    (hd : 0<d) (r4 : 4≤d+t) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    3≤(candidates P t).card := by
  obtain ⟨em,pr,mt⟩ := h.last_geometry un hk free clean
  apply le_trans _ (candidate_count ht em pr mt)
  rw [Nat.choose_symm ht]
  by_cases t2 : t=2
  · have two : 2≤d := by omega
    rw [t2,Nat.choose_self,Nat.mul_one]
    exact (show 3≤2*2 by decide).trans (Nat.mul_le_mul two two)
  · have c : 3≤t.choose 2 := (Nat.choose_le_choose 2 (show 3≤t by omega))
    have pos := Nat.mul_pos hd hd
    exact c.trans (Nat.le_mul_of_pos_left _ pos)

end
end BrownErdosSos.EvenUpper
