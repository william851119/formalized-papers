import NearlyEven.Suffixes
import Mathlib.Order.Interval.Finset.Fin

namespace NearlyEven.Scan
open Finset
open scoped Classical symmDiff
noncomputable section
variable {V : Type*} [LinearOrder V]

/-- A set farther than 2t from every suffix leaves t+1 unselected
positions before t+1 selected positions. -/
theorem ordered_obstruction {A R : Finset V} {t : ℕ} (sub : R⊆A) (out : R∉family A t) :
    ∃ Q₁∈A.powersetCard (t+1),∃ Q₂∈A.powersetCard (t+1),
      Q₁⊆R ∧ Disjoint Q₂ R ∧ ∀x∈Q₁,∀y∈Q₂,x<y := by
  have far (S : Finset V) (hs : S∈suffixes A) : 2*t<(R ∆ S).card :=
    lt_of_not_ge fun le=>out (mem_family.mpr ⟨sub,S,hs,le⟩)
  have nil : R ∆ ∅=R := by ext x; simp [mem_symmDiff]
  have size : 2*t<R.card := by simpa only [nil] using far ∅ (mem_insert_self ..)
  let i : Fin R.card := ⟨t,by omega⟩
  let f := R.orderEmbOfFin rfl
  let Q := (Iic i).map f.toEmbedding
  let pre := (Iio i).map f.toEmbedding
  have cut : f i∈R := orderEmbOfFin_mem ..
  let S := A.filter (fun y=>f i≤y)
  have hs : S∈suffixes A := mem_insert_of_mem (mem_image.mpr ⟨f i,sub cut,rfl⟩)
  have qR : Q⊆R := by intro x hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hx; exact orderEmbOfFin_mem ..
  have qcard : Q.card=t+1 := by rw [card_map,Fin.card_Iic]
  have precard : pre.card=t := by rw [card_map,Fin.card_Iio]
  have left : R \ S⊆pre := by
    intro x hx
    obtain ⟨xr,xs⟩ := mem_sdiff.mp hx
    have e : ∃j,f j=x := by
      have xmap : x∈univ.map f.toEmbedding := by simpa [f] using xr
      exact (mem_map.mp xmap).imp (fun _ d=>d.2)
    obtain ⟨j,rfl⟩ := e
    refine mem_map.mpr ⟨j,mem_Iio.mpr ?_,rfl⟩
    apply f.lt_iff_lt.mp
    exact lt_of_not_ge (fun ge=>xs (mem_filter.mpr ⟨sub xr,ge⟩))
  have lb := card_le_card left
  have ub : (R ∆ S).card≤(R \ S).card+(S \ R).card := card_union_le ..
  have hb := far S hs
  obtain ⟨T,ts,tcard⟩ := exists_subset_card_eq (s:=S \ R) (show t+1≤(S \ R).card by omega)
  have tl (y : V) (hy : y∈T) := mem_sdiff.mp (ts hy)
  refine ⟨Q,mem_powersetCard.mpr ⟨qR.trans sub,qcard⟩,T,mem_powersetCard.mpr
    ⟨fun y hy=>(mem_filter.mp (tl y hy).1).1,tcard⟩,qR,disjoint_left.mpr (fun y hy=>(tl y hy).2),?_⟩
  intro x hx y hy
  obtain ⟨j,ji,rfl⟩ := mem_map.mp hx
  have le := f.monotone (mem_Iic.mp ji)
  have ge := (mem_filter.mp (tl y hy).1).2
  exact lt_of_le_of_ne (le.trans ge) (fun eq=>(tl y hy).2 (eq ▸ orderEmbOfFin_mem ..))

end
end NearlyEven.Scan
