import BrownErdosSos.PackingCounts

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r t k : ℕ} {S : Seed V r t}

def conflictFiber (S : Seed V r t) (k j : ℕ) (C Q : Finset (V ↪ W)) :=
  C.powerset.filter fun M=>M.card=j ∧ Q⊆M ∧ minimalConflict S k M

def coefficient (m i R : ℕ) := (R+1)*2^((i*m+R)^m)

/-- The degree (i=1) and all higher rooted codegrees (2≤i<j) of j-copy conflicts. -/
theorem conflict_degree (strict : StrictFree S.E (r-t) t k) (fit : t≤r) (ht : 0<t)
    (pos : 0<Fintype.card W) {j : ℕ} (three : 3≤j) (C Q : Finset (V ↪ W))
    (small : Q.card<j) (nonempty : Q.Nonempty) :
    let h := (j-Q.card)*(Fintype.card V-t)-(if 2≤Q.card then 1 else 0)
    (conflictFiber S k j C Q).card ≤ coefficient (Fintype.card V) Q.card h*(Fintype.card W)^h := by
  dsimp only
  apply rooted_count _ Q _ pos
  intro M h
  obtain ⟨size,sub,min'⟩ := (mem_filter.mp h).2
  have proper : Q⊂M := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq=>small.ne (eq ▸ size)⟩
  have est := extension_bound fit ht strict min' (by omega) proper nonempty
  rw [card_sdiff_of_subset sub,size] at est
  have mpos : t≤Fintype.card V := by
    obtain ⟨e,he⟩ := S.nonemptyE
    exact fit.trans ((S.uniformE e he) ▸ card_le_univ e)
  have mult : (j-Q.card)*Fintype.card V=(j-Q.card)*(Fintype.card V-t)+(j-Q.card)*t := by
    rw [←Nat.mul_add,Nat.sub_add_cancel mpos]
  omega

/-- The pair-conflict bound is already small enough when only one copy is specified.
It therefore implies both mixed codegree conditions (C3) and (C4). -/
theorem pair_degree (strict : StrictFree S.E (r-t) t k) (girth : GirthAbove S (k/2)) (fit : t≤r)
    (ht : 0<t) (pos : 0<Fintype.card W) (C : Finset (V ↪ W)) (blue : Graph W) (adm : ∀f∈C,Admissible S blue f)
    (f : V ↪ W) : let h := Fintype.card V-t-1
    (conflictFiber S k 2 C {f}).card ≤ coefficient (Fintype.card V) 1 h*(Fintype.card W)^h := by
  dsimp only
  have root := rooted_count (conflictFiber S k 2 C {f}) {f} (Fintype.card V-t-1) pos
  simp only [card_singleton] at root
  apply root
  intro M h
  obtain ⟨hC,size,sub,min'⟩ := mem_filter.mp h
  have bound := pair_extension_bound fit ht strict girth min' size blue (fun g hg=>adm g (mem_powerset.mp hC hg)) f
    (sub (mem_singleton_self _))
  have one : labels {f}=supportOf f := by simp [labels]
  rw [one]
  omega

/-- Count candidate auxiliary edges whose support contains two distinct specified t-sets. -/
theorem two_root_degree (C : Finset (V ↪ W)) (pos : 0<Fintype.card W) (p q : Finset W) (ne : p≠q)
    (ps : p.card=t) (qs : q.card=t) :
    let R := Fintype.card V-t-1
    (C.filter (fun f=>p⊆supportOf f ∧ q⊆supportOf f)).card ≤
      ((R+1)*(2*t+R)^Fintype.card V)*(Fintype.card W)^R := by
  let R := Fintype.card V-t-1
  let U := p∪q
  have big : t<U.card := by
    by_contra! bad
    have pEq : p=U := eq_of_subset_of_card_le subset_union_left (ps ▸ bad)
    have qEq : q=U := eq_of_subset_of_card_le subset_union_right (qs ▸ bad)
    exact ne (pEq.trans qEq.symm)
  have lim : U.card≤2*t := (card_union_le ..).trans (by omega)
  let A := atMost W R
  let B (X : Finset W) := fits (V:=V) (U∪X)
  have subset : (C.filter (fun f=>p⊆supportOf f ∧ q⊆supportOf f))⊆A.biUnion B := by
    intro f hf
    obtain ⟨l,r⟩ := (mem_filter.mp hf).2
    have us : U⊆supportOf f := union_subset l r
    let X := supportOf f\U
    have size : X.card≤R := by
      dsimp [X,R]
      rw [card_sdiff_of_subset us]; simp only [supportOf,card_map,card_univ]
      omega
    refine mem_biUnion.mpr ⟨X,(mem_atMost ..).mpr size,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro x hx
    by_cases h : x∈U
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have count := (card_le_card subset).trans (card_biUnion_le ..)
  have each (X : Finset W) (h : X∈A) : (B X).card≤(2*t+R)^Fintype.card V :=
    (fits_bound ..).trans (Nat.pow_le_pow_left ((card_union_le ..).trans (Nat.add_le_add lim ((mem_atMost ..).mp h))) _)
  have val := count.trans (sum_le_card_nsmul _ _ _ each)
  exact val.trans ((Nat.mul_le_mul_right _ (card_atMost R pos)).trans_eq (by dsimp [R]; ac_rfl))

omit [Fintype W] in
theorem conflict_size (M : Finset (V ↪ W)) (fit : t≤r) (hk : 2≤k) (bad : minimalConflict S k M) :
    2≤M.card ∧ M.card≤k := by
  have low : 2≤M.card := by
    rcases bad.1 with ⟨_,A,sub,low,_,_,mixed⟩|⟨f,hf,g,hg,ne,_⟩
    · by_contra! small
      rcases Nat.eq_zero_or_pos M.card with zero|pos
      · have eq := card_eq_zero.mp zero
        simp [eq,combined] at sub
        simp [sub] at low
      · obtain ⟨f,eq⟩ := card_eq_one.mp (by omega : M.card=1)
        exact mixed f (eq ▸ mem_singleton_self _) (by simpa [eq,combined] using sub)
    · have sz := card_le_card (insert_subset hf (singleton_subset_iff.mpr hg))
      simpa [ne] using sz
  refine ⟨low,?_⟩
  by_cases three : 3≤M.card
  · obtain ⟨match',A,sub,low,high,tight,mixed⟩ := minimal_mixed bad three
    have count := enough_edges A fit match' (all_contribute bad match' sub low high tight mixed)
    rw [slice_all sub] at count
    exact count.trans high
  · omega

end
end BrownErdosSos.Packing
