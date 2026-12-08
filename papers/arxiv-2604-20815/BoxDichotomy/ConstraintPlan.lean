import BoxDichotomy.ConstraintPieces

namespace BoxDichotomy.Constraints
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] {V : P→Type*}

theorem reverse_constraint (B : Family P V) (S : Domains V) {a b : P} (edge : (a,b)∈constraints B S) :
    (b,a)∈constraints B S := by
  obtain ⟨ne,x,hx,y,hy,miss⟩ := (mem_constraint ..).mp edge
  exact (mem_constraint ..).mpr ⟨ne.symm,y,hy,x,hx,fun ⟨w,h,k⟩=>miss ⟨w,k,h⟩⟩

def touches (e : P×P) (i : P) : ℕ := if i=e.1 ∨ i=e.2 then 1 else 0
def visits (L : List (P×P)) (i : P) : ℕ := (L.map (fun e=>touches e i)).sum

omit [Fintype P] in
private theorem disjoint_visits (a b c d i : P) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
    visits [(a,b),(c,d)] i≤1 := by
  by_cases ha : i=a <;> by_cases hb : i=b <;> by_cases hc : i=c <;> by_cases hd : i=d <;>
    simp_all [visits,touches]

omit [Fintype P] in
private theorem triangle_visits (a b c i : P) (ab : a≠b) (ac : c≠a) (bc : c≠b) :
    visits [(a,b),(b,c),(a,c)] i≤2 := by
  by_cases ha : i=a <;> by_cases hb : i=b <;> by_cases hc : i=c <;> simp_all [visits,touches]

private theorem sum_visits (L : List (P×P)) (valid : ∀e∈L,e.1≠e.2) :
    ∑i,visits L i=2*L.length := by
  induction L with
  | nil => simp [visits]
  | cons e L ih =>
    have ne := valid e (by simp)
    have decomp (i : P) : touches e i=(if i=e.1 then 1 else 0)+(if i=e.2 then 1 else 0) := by
      by_cases a : i=e.1 <;> by_cases b : i=e.2 <;> simp_all [touches]
    have eq (i : P) : visits (e::L) i=touches e i+visits L i := rfl
    simp only [eq,sum_add_distrib,decomp,ih (fun x hx=>valid x (by simp [hx]))]
    simp; omega

/-- Either all constraints have a common endpoint, two are disjoint, or three form a triangle.
For each chosen list, record the number of shrinkages surviving deletion of any one part. -/
theorem constraint_plan [Nonempty P] (B : Family P V) (S : Domains V) :
    (∃ last,∀e∈constraints B S,e.1=last ∨ e.2=last) ∨
    ∃ L : List (P×P), (∀e∈L,e∈constraints B S) ∧
      ((L.length=2 ∧ ∀j,3≤∑i∈univ.erase j,visits L i) ∨
       (L.length=3 ∧ ∀j,4≤∑i∈univ.erase j,visits L i)) := by
  classical
  let A := constraints B S
  by_cases star : ∃ last,∀e∈A,e.1=last ∨ e.2=last
  · exact Or.inl star
  right
  push Not at star
  have orient {a b c : P} (h : (a,b)∈A) (t : c=a ∨ c=b) :
      ∃z,(c,z)∈A ∧ (z=a ∨ z=b) := by
    rcases t with rfl|rfl
    · exact ⟨b,h,Or.inr rfl⟩
    · exact ⟨a,reverse_constraint B S h,Or.inl rfl⟩
  have result (L : List (P×P)) (hL : ∀e∈L,e∈A) (j : P) :
      (∑i∈univ.erase j,visits L i)+visits L j=2*L.length :=
    (sum_erase_add _ _ (mem_univ _)).trans (sum_visits L (fun e he=>((mem_constraint ..).mp (hL e he)).1))
  have disjoint_case (a b c d : P) (ab : (a,b)∈A) (cd : (c,d)∈A)
      (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
      ∃ L : List (P×P), (∀e∈L,e∈constraints B S) ∧
        ((L.length=2 ∧ ∀j,3≤∑i∈univ.erase j,visits L i) ∨
         (L.length=3 ∧ ∀j,4≤∑i∈univ.erase j,visits L i)) := by
    let L := [(a,b),(c,d)]
    have mem : ∀e∈L,e∈A := by simp [L,ab,cd]
    refine ⟨L,mem,Or.inl ⟨rfl,fun j=>?_⟩⟩
    have h := result L mem j
    have one : visits L j≤1 := disjoint_visits a b c d j ac ad bc bd
    change _+_=2*2 at h
    omega
  obtain ⟨⟨a,b⟩,ab,_,_⟩ := star (Classical.arbitrary P)
  obtain ⟨⟨c,d⟩,cd,ca,da⟩ := star a
  obtain ⟨⟨u,v⟩,uv,ub,vb⟩ := star b
  change c≠a at ca; change d≠a at da; change u≠b at ub; change v≠b at vb
  by_cases h : b=c ∨ b=d
  · obtain ⟨z,bz,hz⟩ := orient cd h
    have za : z≠a := hz.elim (fun e=>e ▸ ca) (fun e=>e ▸ da)
    by_cases h' : a=u ∨ a=v
    · obtain ⟨w,aw,hw⟩ := orient uv h'
      have wb : w≠b := hw.elim (fun e=>e ▸ ub) (fun e=>e ▸ vb)
      by_cases wz : w=z
      · subst w
        let L := [(a,b),(b,z),(a,z)]
        have mem : ∀e∈L,e∈A := by simp [L,ab,bz,aw]
        refine ⟨L,mem,Or.inr ⟨rfl,fun j=>?_⟩⟩
        have h := result L mem j
        have a_ne_b := ((mem_constraint ..).mp ab).1
        change a≠b at a_ne_b
        have two : visits L j≤2 := triangle_visits a b z j a_ne_b za wb
        change _+_=2*3 at h
        omega
      · exact disjoint_case b z a w bz aw ((mem_constraint ..).mp ab).1.symm wb.symm za (Ne.symm wz)
    · exact disjoint_case a b u v ab uv (fun e=>h' (Or.inl e)) (fun e=>h' (Or.inr e)) ub.symm vb.symm
  · exact disjoint_case a b c d ab cd ca.symm da.symm (fun e=>h (Or.inl e)) (fun e=>h (Or.inr e))

end
end BoxDichotomy.Constraints
