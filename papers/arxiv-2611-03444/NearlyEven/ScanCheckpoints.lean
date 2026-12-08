import NearlyEven.ScanRows

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {k : ℕ}

/-- A surviving x is queried before each selected Y vertex and at termination. -/
def Checked (L : Fin k→Option V) (X Y : Finset V) (u : Tape V) :=
  ∀x∈X,(∀i,yCheck Y (L i)→tapeLabels u (past L i.val) x=1) ∧ tapeLabels u (past L k) x=1
where yCheck (Y : Finset V) (p : Option V) := ∃y∈Y,p=some y

theorem checks_of_run {S X Y : Finset V} {L : Fin k→Option V} {u : Tape V}
    (run : Prefix S (tapeLabels u) L) (stop : choice S (tapeLabels u) (past L k)=none)
    (inside : X⊆S\past L k) (order : ∀x∈X,∀y∈Y,x<y) : Checked L X Y u := by
  intro x hx
  obtain ⟨mem,off⟩ := mem_sdiff.mp (inside hx)
  refine ⟨?_,(choice_none ..).mp stop x (inside hx)⟩
  rintro i ⟨y,hy,eq⟩
  exact ((choice_some ..).mp ((run i).trans eq)).2.2 x
    (mem_sdiff.mpr ⟨mem,fun e=>off (past_mono L i.isLt.le e)⟩) (order x hx y hy)

/-- The parity checks uniquely determine the edges to the selected vertices
of Y. Between consecutive checks precisely one further Y vertex is selected. -/
theorem checkpoints_unique {X Y : Finset V} {L : Fin k→Option V} (sub : Y⊆past L k)
    (off : Disjoint X (past L k)) {u v : Tape V} (agree : AgreeOff (bundle X Y) u v)
    (hu : Checked L X Y u) (hv : Checked L X Y v) : u=v := by
  have dis := off.mono_right sub
  have values (x : V) (hx : x∈X) (j : ℕ) : ∀(i : Fin k),i.val=j→∀y∈Y,L i=some y→
      tapeEdge u x y=tapeEdge v x y := by
    induction j using Nat.strong_induction_on with
    | h j ih=>
      rintro i rfl y hy eq
      let chk (n : ℕ) := n=k ∨ ∃a : Fin k,a.val=n ∧ Checked.yCheck Y (L a)
      have exists_next : ∃n,i.val<n ∧ chk n := ⟨k,i.isLt,Or.inl rfl⟩
      let n := Nat.find exists_next
      have spec : i.val<n ∧ chk n := Nat.find_spec exists_next
      have qeq : tapeLabels u (past L n) x=tapeLabels v (past L n) x := by
        rcases spec.2 with last|⟨a,ha,hit⟩
        · rw [last,(hu x hx).2,(hv x hx).2]
        · rw [←ha,(hu x hx).1 a hit,(hv x hx).1 a hit]
      have all : ∀z∈(past L n).erase y,tapeEdge u x z=tapeEdge v x z := by
        intro z hz
        obtain ⟨zy,mz⟩ := mem_erase.mp hz
        obtain ⟨a,an,za⟩ := mem_past.mp mz
        by_cases zY : z∈Y
        · have before : a.val < i.val := by
            by_contra! bad
            rcases eq_or_lt_of_le bad with tie|lt
            · have e : i=a := Fin.ext tie
              exact zy (Option.some.inj (za.symm.trans (e ▸ eq)))
            · exact (Nat.find_min exists_next an) ⟨lt,Or.inr ⟨a,rfl,z,zY,za⟩⟩
          exact ih _ before a rfl z zY za
        · have xY : x∉Y := fun e=>disjoint_left.mp dis hx e
          exact edge_agree dis agree (by tauto)
      have member := mem_past.mpr ⟨i,spec.1,eq⟩
      unfold tapeLabels at qeq
      rw [label_agree dis agree x] at qeq
      have sums := add_left_cancel qeq
      rw [←add_sum_erase _ _ member,←add_sum_erase _ (tapeEdge v x) member,sum_congr rfl all] at sums
      exact add_right_cancel sums
  funext j
  by_cases m : j∈bundle X Y
  · obtain ⟨x,hx,y,hy,rfl⟩ := mem_bundle.mp m
    obtain ⟨i,_,eq⟩ := mem_past.mp (sub hy)
    have ne : x≠y := fun e=>disjoint_left.mp dis hx (e ▸ hy)
    simpa [tapeEdge,ne] using values x hx i.val i rfl y hy eq
  · exact agree j m

end
end NearlyEven.Scan
