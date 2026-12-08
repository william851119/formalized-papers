import BrownErdosSos.CyclePieces

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {d t k z : ℕ}

def prefixUnion (F : ℕ→Graph V) (m : ℕ) : Graph V := (range m).biUnion F

@[simp] theorem prefix_one (F : ℕ→Graph V) : prefixUnion F 1=F 0 := by simp [prefixUnion]

theorem prefix_step (F : ℕ→Graph V) (m : ℕ) : prefixUnion F (m+1)=prefixUnion F m∪F m := by
  simp [prefixUnion,range_add_one,union_comm]

theorem prefix_mem (F : ℕ→Graph V) {i m : ℕ} (hi : i<m) : F i⊆prefixUnion F m :=
  subset_biUnion_of_mem F (mem_range.mpr hi)

theorem prefix_apart {F : ℕ→Graph V} (apart : ∀i j,i<j → j<z → Disjoint (F i) (F j))
    {m : ℕ} (hm : m<z) : Disjoint (prefixUnion F m) (F m) := by
  apply disjoint_left.mpr
  intro e he ef
  obtain ⟨i,hi,ie⟩ := mem_biUnion.mp he
  exact disjoint_left.mp (apart i m (mem_range.mp hi) hm) ie ef

/-- Claim 2.5. Begin at a piece that can lose one edge while retaining
the outgoing mark. Every size through the entire union is realizable. -/
theorem claim2_5 {F : ℕ→Graph V} {p : ℕ→Finset V}
    (hz : 0<z) (conn : ∀i,i<z → TConnected t (F i))
    (un : ∀i,i<z → Uniform (F i) (d+t))
    (apart : ∀i j,i<j → j<z → Disjoint (F i) (F j))
    (incoming : ∀i,i<z → Supported t (F i) (p i))
    (outgoing : ∀i,i<z → p (i+1)⊆vertices (F i))
    (arity : ∀i,i<z → (p i).card=t)
    (start : ∃S : Supported t (F 0) (p 1),S.edges.card<(F 0).card) :
    ∀m,0<m → m≤z → Prefix d t (prefixUnion F m) (p m) := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro _ bound
    rcases m with _|m
    · obtain ⟨S,room⟩ := start
      simpa using Prefix.start (conn 0 hz) (un 0 hz) S room
    have hm : m+1<z := by omega
    rw [prefix_step]
    exact (ih (by omega) hm.le).append (conn _ hm) (un _ hm) (incoming _ hm)
      (outgoing _ hm) (prefix_apart apart hm) (arity _ hm)

/-- Closing the cycle saves an additional vertex, because two different
t-sets survive in both the last piece and the preceding union. -/
theorem closed_cycle_impossible {H : Graph V} {F : ℕ→Graph V} {p : ℕ→Finset V}
    (hz : 2≤z) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k)
    (inside : ∀i,i<z → F i⊆H) (conn : ∀i,i<z → TConnected t (F i))
    (un : ∀i,i<z → Uniform (F i) (d+t))
    (apart : ∀i j,i<j → j<z → Disjoint (F i) (F j))
    (incoming : ∀i,i<z → Supported t (F i) (p i))
    (outgoing : ∀i,i<z → p (i+1)⊆vertices (F i))
    (arity : ∀i,i<z → (p i).card=t)
    (start : ∃S : Supported t (F 0) (p 1),S.edges.card<(F 0).card)
    (closed : p z=p 0) (distinct : p 0≠p (z-1)) : False := by
  have pos : 0<z := by omega
  let l := z-1
  have lt : l<z := by dsimp [l]; omega
  have one : 0<l := by dsimp [l]; omega
  have next : l+1=z := by dsimp [l]; omega
  have prefixes := claim2_5 pos conn un apart incoming outgoing arity start
  have full := prefixes z pos le_rfl
  have pre := prefixes l one lt.le
  have sub : prefixUnion F z⊆H := biUnion_subset.mpr (fun i hi=>inside i (mem_range.mp hi))
  have first := incoming 0 pos
  have last := incoming l lt
  have p0_first := first.contains.trans (vertices_mono first.inside)
  have p0_last : p 0⊆vertices (F l) := by simpa [next,closed] using outgoing l lt
  have marks : p 0∪p l⊆vertices (prefixUnion F l)∩vertices (F l) :=
    union_subset (subset_inter (p0_first.trans (vertices_mono (prefix_mem F one))) p0_last)
      (subset_inter pre.endpoint (last.contains.trans (vertices_mono last.inside)))
  have overlap : t<(vertices (prefixUnion F l)∩vertices (F l)).card := by
    apply lt_of_lt_of_le _ (card_le_card marks)
    rw [← arity 0 pos]
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,?_⟩)
    intro eq
    have back : p l⊆p 0 := eq ▸ (subset_union_right : p l⊆p 0∪p l)
    exact distinct (eq_of_subset_of_card_le back (by rw [arity _ lt,arity _ pos])).symm
  have fv := (conn l lt).vertex_bound (un l lt)
  have pv := pre.full
  have balance := card_union_add_card_inter (vertices (prefixUnion F l)) (vertices (F l))
  have step := next ▸ prefix_step F l
  have small : (vertices (prefixUnion F z)).card<d*(prefixUnion F z).card+t := by
    rw [step,vertices_union,card_union_of_disjoint (prefix_apart apart lt),Nat.mul_add]
    omega
  by_cases many : k≤(prefixUnion F z).card
  · obtain ⟨_,U,us,uc,uv⟩ := full.realizes k hk many
    exact uv.not_gt (free U (us.trans sub) uc)
  have positive : 0<(prefixUnion F z).card :=
    (card_pos.mpr (conn 0 pos).nonempty).trans_le (card_le_card (prefix_mem F pos))
  have rem := remSize_spec hk positive
  exact clean _ sub ⟨positive,Nat.lt_of_not_ge many,small,full.realizes _ rem.1 rem.2.1⟩

end
end BrownErdosSos
