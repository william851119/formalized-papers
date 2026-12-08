import NearlyEven.PrefixInstance

namespace NearlyEven.Prefix
open Finset EvenDegeneracy EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V] {p : ℝ}

def monochrome {I : Type} (u : I→Bit) := u=(fun _=>0) ∨ u=(fun _=>1)

private theorem conditional_bound (a : V) (hp : 0≤p) (hq : p≤1) (u : firstStar a→Bit)
    (mixed : ¬monochrome u) :
    prob (iidBits p hp hq {e : Pair V // e∉firstStar a})
      (fun v=>¬EvenDegenerate (decode (merge (firstStar a) u v))) ≤ 2*failureRate p (Fintype.card V-2) := by
  have all (j : Bit) : ∃e,u e=j := by
    by_contra! no
    apply mixed
    rcases bit_cases j with rfl|rfl
    · exact Or.inr (funext (fun e=>(bit_cases (u e)).resolve_left (no e)))
    · exact Or.inl (funext (fun e=>(bit_cases (u e)).resolve_right (no e)))
  have find (j : Bit) : ∃b, a≠b ∧ starBit a u b=j := by
    obtain ⟨e,hit⟩ := all j
    obtain ⟨b,ne,eq⟩ := firstEdge_surjective a e
    exact ⟨b,ne,by simp [starBit,ne,eq,hit]⟩
  choose b diff hit using find
  let F (j : Bit) (v : {e : Pair V // e∉firstStar a}→Bit) :=
    (emptyInstance (remaining a (b j)) p hp hq (fun w=>starBit a u w.val)).fails (tape (diff j) u v)
  let P := iidBits p hp hq {e : Pair V // e∉firstStar a}
  have sub (v : {e : Pair V // e∉firstStar a}→Bit) (bad : ¬EvenDegenerate (decode (merge (firstStar a) u v))) :
      ∃j,F j v := by
    let j := stateParity (decode (merge (firstStar a) u v)) univ (fun _=>0)
    exact ⟨j,failure_witness (diff j) hp hq u v bad (hit j).symm⟩
  exact (prob_mono P _ _ sub).trans ((prob_union_le P F).trans (by
    rw [bit_sum,two_mul]
    exact add_le_add (tape_failure (diff 0) hp hq u) (tape_failure (diff 1) hp hq u)))

private theorem monochrome_bound (a : V) (hp : 0≤p) (hq : p≤1) :
    prob (iidBits p hp hq (firstStar a)) monochrome ≤ p^(Fintype.card V-1)+(1-p)^(Fintype.card V-1) := by
  let I := ↥(firstStar a)
  let P := iidBits p hp hq I
  let F (b : Bit) (u : I→Bit) := u=fun _=>b
  have sub (u : I→Bit) (mono : monochrome u) : ∃b,F b u := mono.elim (fun h=>⟨0,h⟩) (fun h=>⟨1,h⟩)
  refine (prob_mono P _ _ sub).trans ((prob_union_le P F).trans ?_)
  have cnt : Fintype.card I=Fintype.card V-1 := by
    change Fintype.card ↥(firstStar a)=_
    rw [Fintype.card_coe,firstStar,star_card,card_erase_of_mem (mem_univ _),card_univ]
  rw [bit_sum]
  have point (b : Bit) : prob P (F b)=P.mass (fun _=>b) := by
    simp only [prob,F,sum_ite_eq',mem_univ,if_true]
  rw [point,point]
  simp [P,iidBits,bitMass,cnt,add_comm]

/-- The final two candidate prefixes are chosen from one exposed star.
Conditional on that star, each candidate costs at most one instance failure. -/
theorem graph_transfer (a : V) (hp : 0≤p) (hq : p≤1) :
    prob (graphLaw V p hp hq) (fun G=>¬EvenDegenerate G) ≤
      p^(Fintype.card V-1)+(1-p)^(Fintype.card V-1)+2*failureRate p (Fintype.card V-2) := by
  let T := firstStar a
  let P := iidBits p hp hq ↥T
  let Q := iidBits p hp hq {e : Pair V // e∉T}
  let E (x : Pair V→Bit) := ¬EvenDegenerate (decode x)
  let err := 2*failureRate p (Fintype.card V-2)
  have nonneg : 0≤err := mul_nonneg (by norm_num) (failureRate_nonneg ..)
  have bound (u : ↥T→Bit) :
      prob Q (fun v=>E (merge T u v)) ≤ (if monochrome u then 1 else 0)+err := by
    by_cases mono : monochrome u
    · rw [if_pos mono]; linarith [prob_le_one Q (fun v=>E (merge T u v))]
    · rw [if_neg mono,zero_add]; exact conditional_bound a hp hq u mono
  have decomp : prob (graphLaw V p hp hq) (fun G=>¬EvenDegenerate G) =
      ∑u,P.mass u*prob Q (fun v=>E (merge T u v)) := by
    rw [graphLaw,prob_after_push]
    change prob (iidBits p hp hq (Pair V)) E=_
    rw [prob_indicator,iid_split p hp hq T]
    simp_rw [prob_indicator,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  calc
    _ = _ := decomp
    _ ≤ ∑u,P.mass u*((if monochrome u then 1 else 0)+err) :=
      sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (bound u) (P.nonneg u))
    _ = prob P monochrome+err := by simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul,prob_indicator]
    _ ≤ _ := add_le_add_left (monochrome_bound a hp hq) err

end
end NearlyEven.Prefix
