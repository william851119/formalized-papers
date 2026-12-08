import NearlyEven.ChildGraph
import NearlyEven.BlockConditional
import NearlyEven.Subvector

namespace NearlyEven.ChildSpec
open Finset EvenDegeneracy EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ}
variable {J : Instance V p n} {A C D : Finset V} {F : Finset (Finset V)} (s : ChildSpec J A C D F)

def flipMask (ω : Coord V→Bit) : Coord ↥(A∪C)→Bit :=
  Sum.elim (fun _=>0) (fun v=>if v.val∈C then shift J D ω v.val else 0)

include s in
private theorem shift_fixed {ω η : Coord V→Bit} (same : ∀i,i∉privateBlock A C → ω i=η i)
    (w : V) : shift J D ω w=shift J D η w := by
  apply sum_congr rfl
  intro x hx
  apply Scan.edge_agrees_of_outside J (S:=A∪C) (A:=C) _ subset_union_right same
  rcases mem_union.mp hx with h|h
  · exact fun inside=>disjoint_left.mp J.disjoint h (s.inB inside)
  · exact fun inside=>(mem_union.mp inside).elim (fun ha=>disjoint_left.mp s.ad ha h)
        (fun hc=>disjoint_left.mp s.dc h hc)

private theorem old_graph (s : ChildSpec J A C D F) {ω η : Coord V→Bit}
    (same : ∀i,i∉privateBlock A C → ω i=η i) {u v : V} (hu : u∈A) (hv : v∈A) :
    (J.graph ω).Adj u v ↔ (J.graph η).Adj u v := by
  by_cases eq : u=v
  · subst v; simp
  let e := pair u v eq
  have off : Sum.inl e∉privateBlock A C :=
    fun h=>(private_edge e rfl).mp h |>.elim (fun m=>disjoint_left.mp s.ac hu m.1)
        (fun m=>disjoint_left.mp s.ac hv m.1)
  have sameBit : encode (J.graph ω) e=encode (J.graph η) e := by
    rw [Scan.encode_graph,Scan.encode_graph,same _ off]
  change e.val∈(J.graph ω).edgeSet ↔ e.val∈(J.graph η).edgeSet
  simpa only [encode,ite_eq_left_iff,zero_ne_one,not_false_eq_true,imp_false,not_not] using
    (show (if e.val∈(J.graph ω).edgeSet then (1:Bit) else 0)=1 ↔
          (if e.val∈(J.graph η).edgeSet then (1:Bit) else 0)=1 from iff_of_eq (congrArg (·=1) sameBit))

/-- On a fixed slice, all shifts are known and the tape on the child is
the restriction of unconditioned parent coordinates followed by those flips. -/
theorem fixed_fails (v : {i : Coord V // i∉privateBlock A C}→Bit) (w : Coord V→Bit) :
    let T := privateBlock A C
    let ω := merge T (fun i=>w i) v
    let base := merge T (fun _=>0) v
    (s.child ω).fails (childTape J A C D ω) ↔ (s.child base).fails
      (xorEquiv (flipMask (J:=J) (A:=A) (C:=C) (D:=D) base) (fun k=>w (up (A∪C) k))) := by
  intro T ω base
  have same (i) (h : i∉T) : ω i=base i := by simp [ω,base,merge,h]
  apply s.child_fails_congr (fun _ hu _ hv=>old_graph s same hu hv)
  · intro u z ne outer
    let e := edgeUp (A∪C) (pair u z ne)
    have live : Sum.inl e∈T := by
      apply (private_edge e (rfl : e.val=s(u.val,z.val))).mpr
      rcases mem_union.mp u.prop with old|fresh
      · exact Or.inr ⟨(mem_union.mp z.prop).resolve_left (fun hz=>outer ⟨old,hz⟩),u.prop⟩
      · exact Or.inl ⟨fresh,z.prop⟩
    change ω (.inl e)=w (.inl e)+0
    simp [ω,merge,live]
  · intro z hz
    change ω (.inr z.val)+(if z.val∈C then shift J D ω z.val else 0)=
      w (.inr z.val)+(if z.val∈C then shift J D base z.val else 0)
    have live : Sum.inr z.val∈T := private_bit.mpr hz
    simp only [hz,if_true,s.shift_fixed same,ω,merge,live,dif_pos]

private theorem rolled_law (ω : Coord V→Bit) (E : (Coord ↥(A∪C)→Bit)→Prop) :
    let H := s.child ω
    let mask := flipMask (J:=J) (A:=A) (C:=C) (D:=D) ω
    prob J.law (fun w=>E (xorEquiv mask (fun i=>w (up (A∪C) i))))=prob H.law E := by
  intro H mask
  rw [prob_indicator,prob_indicator]
  let ρ (k : Coord ↥(A∪C)) := J.rates (up (A∪C) k)
  let lo k := J.rates_nonneg (up (A∪C) k)
  let hi k := J.rates_le_one (up (A∪C) k)
  rw [show J.law=bitPi J.rates J.rates_nonneg J.rates_le_one from rfl,
    subvector_expectation _ _ _ (up (A∪C)) (fun z=>if E (xorEquiv mask z) then 1 else 0),
    flip_expectation ρ lo hi mask (fun z=>if E z then 1 else 0)]
  have rates (k : Coord ↥(A∪C)) : flipRate (ρ k) (mask k)=H.rates k := by
    cases k with
    | inl e => simp [mask,flipMask,flipRate,ρ,Instance.rates,up]
    | inr z =>
      by_cases hz : z.val∈C <;> simp [mask,flipMask,hz,ρ,up,H,child,Instance.rates,flipRate]
  apply sum_congr rfl
  intro z _
  congr 1
  exact prod_congr rfl (fun k _=>congrArg (fun t=>bitMass t (z k)) (rates k))

theorem child_slice_cap :
    SliceCap J.rates J.rates_nonneg J.rates_le_one (privateBlock A C)
      (fun ω=>(s.child ω).fails (childTape J A C D ω)) (failureRate p C.card) := by
  intro v
  let T := privateBlock A C
  let base := merge T (fun _=>0) v
  let H := s.child base
  let E (u : ↥T→Bit) := let ω := merge T u v; (s.child ω).fails (childTape J A C D ω)
  change prob (sliceLaw J.rates J.rates_nonneg J.rates_le_one T) E≤_
  have restore : prob J.law (fun ω=>E (fun i=>ω i)) = prob (sliceLaw J.rates J.rates_nonneg J.rates_le_one T) E := by
    rw [prob_indicator,prob_indicator]
    exact restrict_expectation _ _ _ T (fun u=>if E u then 1 else 0)
  rw [←restore]
  let mask := flipMask (J:=J) (A:=A) (C:=C) (D:=D) base
  have eq (ω : Coord V→Bit) : E (fun i=>ω i) ↔ H.fails (xorEquiv mask (fun k=>ω (up (A∪C) k))) :=
    s.fixed_fails v ω
  have same := prob_congr_support J.law _ _ (fun ω _=>eq ω)
  exact same.le.trans ((s.rolled_law base H.fails).le.trans H.le_failureRate)

end
end NearlyEven.ChildSpec
