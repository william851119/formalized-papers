import EdgeInducibility.LocalPathHost
import EdgeInducibility.LocalPathUpper
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination

namespace EdgeInducibility.LocalGraph.PathHost
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

def baseGraph (k : ℕ) := (skeleton k).clone part

private def earlyEmb (b : Bool) : Fin k ↪ Host k := ⟨fun i=>early i b,fun _ _ e=>congrArg Prod.fst (Sum.inl.inj e)⟩
private def lateEmb (b : Bool) : Fin k ↪ Host k := ⟨late b,fun _ _ e=>congrArg Prod.snd (Sum.inr.inj e)⟩

private theorem side_iff (c u : Host k) (s : Bool) :
    u∈(baseGraph k).side c s ↔ color (part c)≠color (part u) ∧ s=flag (part c) (part u) := by
  simp only [side,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨t,sg⟩
    have h := sg s t
    simp only [baseGraph,clone,skeleton,eq_self, and_self,if_true] at h
    split at h <;> grind
  · rintro ⟨ne,rfl⟩
    exact ⟨flag (part u) (part c),fun i j=>by simp [baseGraph,clone,skeleton,ne]⟩

theorem base_count_degrees (k : ℕ) : copies pathThree (baseGraph k)=
    ∑c,((baseGraph k).side c false).card*((baseGraph k).side c true).card := by
  let G := baseGraph k
  let flags := (Σ c : Host k, ↥(G.side c false) × ↥(G.side c true))
  have wedge (p : flags) : G.Wedge p.1 p.2.1.val p.2.2.val := by
    have h := (side_iff _ _ _).mp p.2.1.prop
    have h' := (side_iff _ _ _).mp p.2.2.prop
    have same : color (part p.2.1.val)=color (part p.2.2.val) := by
      cases v : color (part p.1) <;> cases x : color (part p.2.1.val) <;>
        cases y : color (part p.2.2.val) <;> simp_all
    exact ⟨(mem_filter.mp p.2.1.prop).2,(mem_filter.mp p.2.2.prop).2,
      fun i j=>by simp [G,baseGraph,clone,skeleton,same]⟩
  let key (c u v : Host k) : Finset (Host k) := {c,u,v}
  let f (p : flags) : copySets pathThree G :=
    ⟨key p.1 p.2.1.val p.2.2.val,by convert (wedge p).copy using 1; ext; simp [key]⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨c,⟨u,hu⟩,⟨v,hv⟩⟩ ⟨d,⟨x,hx⟩,⟨y,hy⟩⟩ eq
      have sets := congrArg Subtype.val eq
      change key c u v=key d x y at sets
      have sets' : ({c,u,v}:Finset (Host k))={d,x,y} := sets
      have h := (wedge ⟨c,⟨u,hu⟩,⟨v,hv⟩⟩).triple_injective (wedge ⟨d,⟨x,hx⟩,⟨y,hy⟩⟩)
      have eq' : c=d ∧ u=x ∧ v=y := h (by convert sets' using 1 <;> ext <;> simp)
      rcases eq' with ⟨rfl,rfl,rfl⟩
      rfl
    · rintro ⟨S,hS⟩
      obtain ⟨c,u,v,eq,wd⟩ := wedge_of_copy hS
      refine ⟨⟨c,⟨u,mem_filter.mpr ⟨mem_univ _,wd.negative⟩⟩,⟨v,mem_filter.mpr ⟨mem_univ _,wd.positive⟩⟩⟩,Subtype.ext ?_⟩
      change key c u v=S
      rw [eq]
      ext z
      simp [key]
  have ct := Fintype.card_congr (Equiv.ofBijective f bij)
  simpa only [flags,G,copies,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe] using ct.symm

private theorem degree_base (c : Host k) : ((baseGraph k).neighbors c).card=2*k := by
  let b := !(color (part c))
  have eq : (baseGraph k).neighbors c=univ.map (earlyEmb b) ∪ univ.map (lateEmb b) := by
    ext u
    simp only [neighbors,mem_union,side_iff]
    have drop (p q s : Bool) : (p≠q ∧ false=s ∨ p≠q ∧ true=s) ↔ p≠q := by cases s <;> simp
    rw [drop]
    rcases u with ⟨i,a⟩|⟨a,i⟩
    · change (color (part c)≠a) ↔ _
      cases q : color (part c) <;> cases a <;> simp [earlyEmb,lateEmb,b,q]
    · change (color (part c)≠a) ↔ _
      cases q : color (part c) <;> cases a <;> simp [earlyEmb,lateEmb,b,q]
  rw [eq,card_union_of_disjoint]
  · simp
    omega
  · apply disjoint_left.mpr
    intro u a c
    obtain ⟨_,_,rfl⟩ := mem_map.mp a
    obtain ⟨_,_,e⟩ := mem_map.mp c
    cases e

private theorem early_negative (i : Fin k) (b : Bool) :
    ((baseGraph k).side (early i b) false).card=i.val+b.toNat := by
  let A := if b then Finset.Iic i else Finset.Iio i
  have eq : (baseGraph k).side (early i b) false = A.map (earlyEmb (!b)) := by
    ext u
    rw [side_iff]
    rcases u with ⟨j,a⟩|⟨a,j⟩
    · cases b <;> cases a <;>
        simp [A,earlyEmb,part,color,flag,number]
      all_goals omega
    · cases a <;> cases b <;> simp [A,earlyEmb,part,color,flag]
  rw [eq,card_map]
  cases b <;> simp [A,Fin.card_Iic,Fin.card_Iio]

private theorem late_negative (i : Fin k) (b : Bool) :
    ((baseGraph k).side (late b i) false).card=k := by
  have eq : (baseGraph k).side (late b i) false=univ.map (earlyEmb (!b)) := by
    ext u
    rw [side_iff]
    rcases u with ⟨j,a⟩|⟨a,j⟩ <;> cases a <;> cases b <;> simp [earlyEmb,color,part,flag]
  rw [eq,card_map,card_univ,Fintype.card_fin]

private theorem base_formula (k : ℕ) :
    (copies pathThree (baseGraph k):ℝ) =
      (∑i : Fin k, ((i.val:ℝ)*(2*k-i.val)+(i.val+1:ℝ)*(2*k-i.val-1))) + 2*(k:ℝ)^3 := by
  let minus (v : Host k) : ℝ := ((baseGraph k).side v false).card
  have atVertex (c : Host k) : ((((baseGraph k).side c false).card*((baseGraph k).side c true).card:ℕ):ℝ)
      =minus c*(2*k-minus c) := by
    have split := congrArg (fun n : ℕ=>(n:ℝ)) ((baseGraph k).degree_split c)
    rw [degree_base] at split
    push_cast at split ⊢
    unfold minus
    rw [show (((baseGraph k).side c true).card:ℝ)=2*k-((baseGraph k).side c false).card by linarith]
  rw [base_count_degrees,Nat.cast_sum]
  simp_rw [atVertex]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [minus,early_negative,late_negative,Bool.toNat_false,Bool.toNat_true,Fintype.sum_bool,
    Nat.cast_add,Nat.cast_zero,Nat.cast_one,add_zero,sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,Nat.cast_ofNat,nsmul_eq_mul]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · ring

private theorem square_sums (k : ℕ) :
    2*(∑ i∈range k,(i:ℝ))=(k:ℝ)*(k-1) ∧
    6*(∑ i∈range k,(i:ℝ)^2)=(k:ℝ)*(k-1)*(2*k-1) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    simp only [sum_range_succ,Nat.cast_succ]
    constructor <;> nlinarith [ih.1,ih.2]

/-- Exact count in the uniterated 4k-vertex graph of Figure 8. -/
theorem base_count_exact (k : ℕ) : 3*(copies pathThree (baseGraph k):ℝ)+k=10*(k:ℝ)^3 := by
  rw [base_formula]
  let poly (i : ℕ) : ℝ := (i:ℝ)*(2*k-i)+(i+1:ℝ)*(2*k-i-1)
  change 3*((∑i : Fin k,poly i.val)+2*(k:ℝ)^3)+k=10*(k:ℝ)^3
  rw [Fin.sum_univ_eq_sum_range]
  dsimp only [poly]
  have summand (i : ℕ) : (i:ℝ)*(2*k-i)+(i+1:ℝ)*(2*k-i-1) =
      (4*k-2)*(i:ℝ)-2*(i:ℝ)^2+(2*k-1) := by ring
  simp_rw [summand]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum]
  simp only [sum_const,card_range,nsmul_eq_mul]
  obtain ⟨lin,sq⟩ := square_sums k
  linear_combination (3*(2*(k:ℝ)-1))*lin-sq

end
end EdgeInducibility.LocalGraph.PathHost
