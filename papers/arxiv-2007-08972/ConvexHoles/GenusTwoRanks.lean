import ConvexHoles.GenusTwoBranches
import ConvexHoles.PoleAlgebra
import ConvexHoles.PoleSeparation

namespace ConvexHoles
open PowerSeries Submodule Finset
open scoped Classical
noncomputable section

private def Uj (k : Fin 5 → ℕ) : JetProduct k := fun i => jet _ (genusU i)
private def Vj (k : Fin 5 → ℕ) : JetProduct k := fun i => jet _ (genusV i)
private def Wj (k : Fin 5 → ℕ) : JetProduct k := fun i => jet _ (genusW i)
private def G : Finset ℕ := {1,2}
private def basis (k : Fin 5 → ℕ) := trigonalBasis (Uj k) (Vj k) (Wj k)

private theorem jet_relations (k : Fin 5 → ℕ) : TrigonalRelations (Uj k) (Vj k) (Wj k) := by
  refine ⟨?_,?_,?_⟩ <;> funext i
  · simpa [Uj,Vj,Wj] using congrArg (jet (k i)) (genus_relations i).1
  · simpa [Uj,Vj,Wj] using congrArg (jet (k i)) (genus_relations i).2.1
  · simpa [Uj,Vj,Wj] using congrArg (jet (k i)) (genus_relations i).2.2

private theorem gap_zero (k : Fin 5 → ℕ) (j : ℕ) (h : j∈G) : basis k j=0 := by
  simp only [G,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> simp [basis,trigonalBasis]

private theorem leading (k : Fin 5 → ℕ) (a b : ℕ) (ha : a∉G) (hb : b∉G) :
    basis k a * basis k b - basis k (a+b) ∈ poleSpan BitField (basis k) (a+b) :=
  trigonal_leading _ _ _ (jet_relations k) ha hb

private theorem genus_full (k : Fin 5 → ℕ) : span BitField (Set.range (basis k))=⊤ := by
  let S := poleAlgebra (basis k) G (by simp [basis,trigonalBasis]) (gap_zero k) (leading k)
  have mem (n : ℕ) : basis k n∈S := subset_span (Set.mem_range_self n)
  have u : Uj k∈S := by simpa [basis,trigonalBasis] using mem 3
  have v : Vj k∈S := by simpa [basis,trigonalBasis] using mem 4
  have w : Wj k∈S := by simpa [basis,trigonalBasis] using mem 5
  have full : S=⊤ := by
    apply jet_patch
    · intro i
      let a := constantCoeff (genusU i)
      let b := constantCoeff (genusV i)
      let c := constantCoeff (genusW i)
      let f := fun j => (1+(genusU j-C a))*(1+(genusV j-C b))*(1+(genusW j-C c))
      refine ⟨f,?_,?_⟩
      · convert S.mul_mem (S.mul_mem (S.add_mem S.one_mem (S.sub_mem u (S.algebraMap_mem a)))
              (S.add_mem S.one_mem (S.sub_mem v (S.algebraMap_mem b))))
              (S.add_mem S.one_mem (S.sub_mem w (S.algebraMap_mem c))) using 1
        funext j
        change jet (k j) ((1+(genusU j-C a))*(1+(genusV j-C b))*(1+(genusW j-C c))) =
          (1+(jet (k j) (genusU j)-jet (k j) (C a)))*
            (1+(jet (k j) (genusV j)-jet (k j) (C b)))*
            (1+(jet (k j) (genusW j)-jet (k j) (C c)))
        simp
      · intro j
        have key (p q : BitField) : 1+(q-p)=if q=p then 1 else 0 := by fin_cases p <;> fin_cases q <;> decide
        simp only [f,map_mul,map_add,map_sub,map_one,constantCoeff_C,key]
        by_cases eq : j=i
        · subst j; simp [a,b,c]
        · have ne : ¬ (constantCoeff (genusU j)=a ∧ constantCoeff (genusV j)=b ∧ constantCoeff (genusW j)=c) :=
            fun h => eq (genus_labels_injective (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)))
          split_ifs <;> simp_all
    · exact genus_local_parameter k S u v w
  change S.toSubmodule=⊤
  rw [full]; rfl

private def orderIndex (j : ℕ) := if j=0 then 0 else j+2

/-- Enumerate the one-point basis by its nongap pole orders 0,3,4,5,…. -/
def genusTwoRows (j : ℕ) (i : Fin 5) : FormalBits :=
  trigonalBasis (genusU i) (genusV i) (genusW i) (orderIndex j)

private theorem rows_eq (k : Fin 5 → ℕ) (j : ℕ) :
    (fun i => jet (k i) (genusTwoRows j i)) = basis k (orderIndex j) := by
  funext i
  unfold genusTwoRows basis trigonalBasis
  split_ifs <;> simp [Uj,Vj,Wj]

theorem genus_two_jet_spans (m : ℕ) (k : Fin 5 → ℕ) (hm : 2<m) (size : (∑ i,k i)=m-2) :
    span BitField ((fun j i => jet (k i) (genusTwoRows j i)) '' Set.Iio m)=⊤ := by
  have eq := pole_interpolation (K:=BitField) (basis k) G (gap_zero k) (leading k) (genus_full k)
  have card : G.card=2 := by decide
  rw [jetProduct_finrank,size,card,show m-2+2*2=m+2 by omega] at eq
  rw [←eq]
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨j,hj,rfl⟩
    change j<m at hj
    change (fun i => jet (k i) (genusTwoRows j i))∈_
    rw [rows_eq]
    exact subset_span ⟨orderIndex j,by unfold orderIndex; split <;> change _ < m+2 <;> omega,rfl⟩
  · rintro _ ⟨n,hn,rfl⟩
    change n<m+2 at hn
    by_cases gap : n∈G
    · rw [gap_zero k n gap]; exact zero_mem _
    · have ex : ∃ j<m,orderIndex j=n := by
        refine ⟨n-2,by omega,?_⟩
        simp only [G,mem_insert,mem_singleton] at gap
        unfold orderIndex; split <;> omega
      obtain ⟨j,hj,rfl⟩ := ex
      exact subset_span ⟨j,hj,rows_eq k j⟩

theorem genus_two_jet_independent (m : ℕ) (hm : 2<m) :
    LinearIndependent BitField (fun j : Fin m => fun i : Fin 5 => jet m (genusTwoRows j.val i)) := by
  let k : Fin 5 → ℕ := fun _ => m
  let h := fun j : Fin m => orderIndex j.val
  have inc : StrictMono h := by
    intro i j hij; have h' := hij; change i.val<j.val at h'
    dsimp [h,orderIndex]; split <;> split <;> omega
  have nongap (j : Fin m) : h j∉G := by
    simp only [h,orderIndex,G,mem_insert,mem_singleton]
    split <;> omega
  have small (j : Fin m) : h j+G.card<Module.finrank BitField (JetProduct k) := by
    have card : G.card=2 := by decide
    simp only [jetProduct_finrank,k,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,card,h,orderIndex]
    split <;> omega
  have rows : (fun j : Fin m => fun i : Fin 5 => jet m (genusTwoRows j.val i))=
      (fun j : Fin m => basis k (h j)) := funext (fun j => rows_eq k j.val)
  rw [rows]
  exact linearIndependent_nongap_poles (K:=BitField) (basis k) G (gap_zero k) (leading k)
    (genus_full k) h inc nongap small

end
end ConvexHoles
