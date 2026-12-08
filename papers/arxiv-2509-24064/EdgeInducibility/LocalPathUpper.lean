import EdgeInducibility.LocalPath
import EdgeInducibility.DensityScale

namespace EdgeInducibility.LocalGraph
open Finset Filter
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : LocalGraph V)

/-- Only pairs joined by exactly one edge can occur as edges of an induced path. -/
def side (c : V) (s : Bool) := univ.filter fun u=>∃t,G.Single c u s t
def neighbors (c : V) := G.side c false ∪ G.side c true

theorem degree_split (c : V) : (G.neighbors c).card=(G.side c false).card+(G.side c true).card := by
  apply card_union_of_disjoint
  refine disjoint_left.mpr ?_
  intro u hf ht
  obtain ⟨_,p⟩ := (mem_filter.mp hf).2
  obtain ⟨_,q⟩ := (mem_filter.mp ht).2
  exact Bool.false_ne_true (p.unique q).1

private theorem mem_neighbors {c u : V} {i j : Bool} (h : G.Single c u i j) : u∈G.neighbors c := by
  cases i
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,_,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,_,h⟩)

private theorem not_neighbors {c u : V} (h : G.Null c u) : u∉G.neighbors c := by
  intro m
  rcases mem_union.mp m with hf|ht
  · obtain ⟨_,p⟩ := (mem_filter.mp hf).2
    exact p.not_null h
  · obtain ⟨_,p⟩ := (mem_filter.mp ht).2
    exact p.not_null h

private abbrev PathCopies := ↥(copySets pathThree G)



private theorem descriptions (A : PathCopies G) : ∃c u v, A.val={c,u,v} ∧ G.Wedge c u v :=
  wedge_of_copy A.property

private theorem path_counts :
    copies pathThree G ≤ ∑c,(G.side c false).card*(G.side c true).card ∧
    2*copies pathThree G ≤ ∑c,(G.neighbors c).card*(G.neighbors c)ᶜ.card := by
  choose c u v sets wedge using G.descriptions
  let centers (A : PathCopies G) : Σ c : V, ↥(G.side c false) × ↥(G.side c true) :=
    ⟨c A,⟨u A,mem_filter.mpr ⟨mem_univ _,(wedge A).negative⟩⟩,
      ⟨v A,mem_filter.mpr ⟨mem_univ _,(wedge A).positive⟩⟩⟩
  have inj : Function.Injective centers := by
    intro A B eq
    have hc := congrArg Sigma.fst eq
    have hu := congrArg (fun e : Σ c : V, ↥(G.side c false) × ↥(G.side c true)=>e.2.1.val) eq
    have hv := congrArg (fun e : Σ c : V, ↥(G.side c false) × ↥(G.side c true)=>e.2.2.val) eq
    exact Subtype.ext (by simp only [sets,show c A=c B from hc,show u A=u B from hu,show v A=v B from hv])
  let marked (A : PathCopies G) (b : Bool) := if b then v A else u A
  have member (A : PathCopies G) (b : Bool) : c A∈G.neighbors (marked A b) := by
    cases b
    · obtain ⟨_,h⟩ := (wedge A).negative
      exact G.mem_neighbors h.reverse
    · obtain ⟨_,h⟩ := (wedge A).positive
      exact G.mem_neighbors h.reverse
  have missing (A : PathCopies G) (b : Bool) : marked A (!b) ∈ (G.neighbors (marked A b))ᶜ := by
    cases b
    · exact mem_compl.mpr (G.not_neighbors (wedge A).missing)
    · exact mem_compl.mpr (G.not_neighbors (wedge A).missing.reverse)
  let ends (p : PathCopies G × Bool) : Σ z : V, ↥(G.neighbors z) × ↥(G.neighbors z)ᶜ :=
    ⟨marked p.1 p.2,⟨c p.1,member _ _⟩,⟨marked p.1 (!p.2),missing _ _⟩⟩
  have inj' : Function.Injective ends := by
    rintro ⟨A,a⟩ ⟨B,b⟩ eq
    have h1 : marked A a=marked B b := congrArg Sigma.fst eq
    have h2 : c A=c B := congrArg (fun e : Σ z : V, ↥(G.neighbors z) × ↥(G.neighbors z)ᶜ=>e.2.1.val) eq
    have h3 : marked A (!a)=marked B (!b) :=
      congrArg (fun e : Σ z : V, ↥(G.neighbors z) × ↥(G.neighbors z)ᶜ=>e.2.2.val) eq
    have repr (T : PathCopies G) (s : Bool) : T.val={c T,marked T s,marked T (!s)} := by
      cases s <;> rw [sets T] <;> ext z <;> simp [marked,or_comm]
    have same : A=B := Subtype.ext (by rw [repr A a,repr B b,h1,h2,h3])
    subst B
    have ab : a=b := by
      cases a <;> cases b <;> simp_all [marked,(wedge A).ends_ne,Ne.symm (wedge A).ends_ne]
    exact Prod.ext rfl ab
  constructor
  · simpa only [PathCopies,copies,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective centers inj
  · simpa only [PathCopies,copies,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.mul_comm] using Fintype.card_le_of_injective ends inj'

/-- The signed-wedge and edge–nonedge double counts from Theorem 4.13. -/
theorem path_count_upper : 9*(copies pathThree G : ℝ) ≤ (Fintype.card V:ℝ)^3 := by
  let n : ℝ := Fintype.card V
  let p (v : V) : ℝ := (G.side v true).card
  let m (v : V) : ℝ := (G.side v false).card
  let d (v : V) : ℝ := (G.neighbors v).card
  obtain ⟨a,b⟩ := G.path_counts
  have ha : (copies pathThree G:ℝ) ≤ ∑v,m v*p v := by dsimp only [m,p]; exact_mod_cast a
  have hb : 2*(copies pathThree G:ℝ) ≤ ∑v,d v*(n-d v) := by
    have eq (v : V) : ((G.neighbors v)ᶜ.card:ℝ)=n-d v := by
      rw [card_compl,Nat.cast_sub (card_le_univ _)]
    have cast : 2*(copies pathThree G:ℝ) ≤ ∑v,d v*((G.neighbors v)ᶜ.card:ℝ) := by dsimp only [d]; exact_mod_cast b
    simpa only [eq] using cast
  have contribution (v : V) : 3*(m v*p v+d v*(n-d v)) ≤ n^2 := by
    have split : d v=m v+p v := by dsimp only [d,m,p]; exact_mod_cast G.degree_split v
    rw [split]
    nlinarith [sq_nonneg (m v-p v),sq_nonneg (2*n-3*(m v+p v))]
  have total := sum_le_sum (s:=univ) (fun v _=>contribution v)
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at total
  change 3*(_+_)≤n*n^2 at total
  change _≤n^3
  linarith [show n*n^2=n^3 by ring]

theorem path_inducibility_upper : pathThree.inducibility false≤2/3 := by
  let f (n : ℕ) := pathThree.extremum n false
  have eq := limsup_choose_normalization 3 f (fun n=>by simpa [f] using pathThree.extremum_le_choose n false)
  have cap : ∀ᶠ n : ℕ in atTop,(f n:ℝ)/(n:ℝ)^3 ≤ 1/9 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨H,_,count⟩ := pathThree.extremum_attained n false
    have finite := H.path_count_upper
    rw [Fintype.card_fin,count] at finite
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp only [f]
    linarith
  have bound := limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall (fun n : ℕ=>show 0≤(f n:ℝ)/(n:ℝ)^3 by positivity))) cap
  rw [eq] at bound
  change limsup (fun n : ℕ=>(f n:ℝ)/(n.choose 3)) atTop ≤ _
  norm_num [Nat.factorial] at bound
  linarith

end
end EdgeInducibility.LocalGraph
