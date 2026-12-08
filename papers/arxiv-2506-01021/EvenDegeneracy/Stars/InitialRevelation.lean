import EvenDegeneracy.Stars.PairedLaw

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy Filter Real
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {B C A : Finset V} {s t N M : ℕ}
variable (D : Side (↥B) s N) (E : Side (↥C) t M)

theorem total_split (d : Disjoint B C) (x : Pair V→Bit) :
    ∑e,x e=(∑e,sideBits B x e)+(∑e,sideBits C x e)+(∑e,outside (interior B C) x e) := by
  let S := interior B C
  have every := Fintype.sum_subtype_add_sum_subtype (fun i : Pair V=>i∈S) x
  rw [show Subtype.fintype (fun i : Pair V=>i∈S)=Finset.Subtype.fintype S from Subsingleton.elim ..] at every
  rw [←every]
  congr 1
  rw [←(unionEquiv d).sum_comp,Fintype.sum_sum_type]
  rfl

/-- Observation 5.6. Exterior edges, the two surviving parities and the
chronological auxiliary rows determine the total edge parity. -/
theorem observation5_6 (d : Disjoint B C) {x y : Pair V→Bit}
    (out : outside (interior B C) x=outside (interior B C) y)
    (bk : parity (sideBits B x) (internal D.kept)=parity (sideBits B y) (internal D.kept))
    (ck : parity (sideBits C x) (internal E.kept)=parity (sideBits C y) (internal E.kept))
    (bq : D.auxiliaryQueries (sideBits B x)=D.auxiliaryQueries (sideBits B y))
    (cq : E.auxiliaryQueries (sideBits C x)=E.auxiliaryQueries (sideBits C y)) :
    (∑e,x e)=∑e,y e := by
  rw [total_split d x,total_split d y,out]
  exact congrArg (·+_) (congrArg₂ (·+·) (D.observation5_6_side bk bq) (E.observation5_6_side ck cq))

theorem initial_revelation_determined (d : Disjoint B C) (ab : Disjoint A B) (ac : Disjoint A C)
    (η : ℕ) {x y : Pair V→Bit} (eq : fixedInfo D E η x=fixedInfo D E η y) :
    Random.revealed A (decode x)=Random.revealed A (decode y) := by
  have out := (Prod.mk.inj eq).1
  obtain ⟨lb,rc⟩ := Prod.mk.inj (Prod.mk.inj eq).2
  have agree (e : Pair V) (he : e∉interior B C) : x e=y e := congrFun out ⟨e,he⟩
  have inA : inside (internal A) x=inside (internal A) y := by
    funext e
    apply agree
    intro he
    rcases mem_union.mp he with hb|hc
    · exact disjoint_left.mp (disjoint_internal ab) e.prop hb
    · exact disjoint_left.mp (disjoint_internal ac) e.prop hc
  apply Prod.ext
  · change (decode x).induce (A:Set V)=(decode y).induce (A:Set V)
    rw [←decodeInside_eq,←decodeInside_eq,inA]
  · apply Prod.ext
    · funext a
      change (neighborCount (decode x) univ a.val:Bit)=(neighborCount (decode y) univ a.val:Bit)
      rw [←parity_star_degree,←parity_star_degree]
      apply sum_congr rfl
      intro e he
      apply agree
      intro hin
      have no {S : Finset V} (dis : Disjoint A S) (inside : e∈internal S) :
          False := by
        obtain ⟨lo,hi⟩ := mem_edges.mp inside
        have ha : a.val∉S := fun h=>disjoint_left.mp dis a.prop h
        rcases mem_row.mp he with h|h <;> grind
      exact (mem_union.mp hin).elim (no ab) (no ac)
    · change ((decode x).edgeFinset.card:Bit)=((decode y).edgeFinset.card:Bit)
      have ex : encode (decode x)=x := (edgeCoordinates V).left_inv x
      have ey : encode (decode y)=y := (edgeCoordinates V).left_inv y
      rw [←total_encoded,←total_encoded,ex,ey,total_split d x,total_split d y,out]
      exact congrArg (·+_) (congrArg₂ (·+·) (D.total_of_raw η lb) (E.total_of_raw η rc))

theorem atValue_live {Ω Z : Type*} [Fintype Ω] (P : Law Ω) (f : Ω→Z) (x : Ω)
    (live : 0<P.mass x) : 0<(atValue P f x live).mass x := by
  change 0<(if f x=f x then P.mass x else 0)/_
  rw [if_pos rfl]
  exact div_pos live (live.trans_le (mass_le_prob P _ rfl))

theorem fixed_after_initial {p : ℝ} (hp : 0<p) (hq : p<1) (d : Disjoint B C)
    (ab : Disjoint A B) (ac : Disjoint A C) (η : ℕ) (x : Pair V→Bit) :
    let P := edgeLaw V p hp hq
    let f := Random.revealed A ∘ decode
    let live := edgeLaw_positive p hp hq x
    atValue (atValue P f x live) (fixedInfo D E η) x (atValue_live P f x live)=
      atValue P (fixedInfo D E η) x live := by
  dsimp only
  rw [atValue_pair]
  apply atValue_congr
  intro y
  exact Prod.mk.injEq .. |>.to_iff |>.trans (and_iff_right_of_imp (initial_revelation_determined D E d ab ac η))

end
end EvenDegeneracy.Stars
