import SmallVC.SingletonCountMixed
import Mathlib.Data.Nat.Choose.Vandermonde

namespace SmallVC.SingletonCount
open Finset
open scoped Classical
noncomputable section

/-- Claim 5.6(3). A set avoiding the good vertices and their sole terminal
forbids a further code for every choice of d−1 good vertices. -/
theorem claim5_6_three {n d : ℕ} {F : Finset (Finset (Fin n))} {G : Finset (Fin n)}
    {b : Fin n→Fin n} (hd : 2≤d) (uni : Uniform F (d+1))
    (bad : ∀ a∈G,b a∉G) (closed : ∀ A∈F, ∀ a∈A, a∈G → b a∈A)
    (witnesses : UniformWitness F 1) (z : Fin n) (hz : z∉G)
    (singleton : ∀ a∈G,b a=z) {A₀ : Finset (Fin n)} (h₀ : A₀∈F)
    (disjoint : Disjoint A₀ G) (absent : z∉A₀) :
    (hitFamily F G).card + (n-1-G.card).choose d + G.card.choose (d-1) ≤
      (n-1).choose d := by
  obtain ⟨W,miss,wsize⟩ := witnesses A₀ h₀
  obtain ⟨v,rfl⟩ := card_eq_one.mp wsize
  have v₀ : v∈A₀ := miss.1 (mem_singleton_self v)
  have vG : v∉G := disjoint_left.mp disjoint v₀
  have vz : v ≠ z := fun eq => absent (eq ▸ v₀)
  let M := (G.powersetCard (d-1)).image (insert v)
  have size : M.card=G.card.choose (d-1) := by
    rw [←card_powersetCard]; apply card_image_of_injOn
    intro T hT U hU eq
    have out {X : Finset (Fin n)} (m : X∈G.powersetCard (d-1)) : v∉X :=
      fun hx => vG ((mem_powersetCard.mp m).1 hx)
    simpa [erase_insert (out hT),erase_insert (out hU)] using congrArg (fun S => S.erase v) eq
  have sub : M⊆target G z d := by
    intro X h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<T.card)
    refine target_mem.mpr ⟨?_,?_,x,mem_inter.mpr ⟨mem_insert_of_mem hx,sub hx⟩⟩
    · rw [card_insert_of_notMem (fun h => vG (sub h)),sz]; omega
    · simp only [mem_insert]; exact fun h => h.elim vz.symm (fun hz' => hz (sub hz'))
  have omitted (A) (ha : A∈hitFamily F G) : encode G b z A∉M := by
    obtain ⟨af,hit⟩ := mem_filter.mp ha
    obtain ⟨a,aa,ag,tt⟩ := terminal_spec (b:=b) (z:=z) hit
    have tz := tt.trans (singleton a ag)
    have za := (singleton a ag) ▸ closed A af a aa ag
    have er : encode G b z A=A.erase z := by simp [encode,tz]
    intro h
    obtain ⟨T,ht,eq⟩ := mem_image.mp h
    have shape : A=insert z (insert v T) := by rw [eq,er,insert_erase za]
    apply miss.2 A af
    ext x
    simp only [mem_inter,shape,mem_insert,mem_singleton]
    constructor
    · rintro ⟨xa,(rfl|rfl|xt)⟩
      · exact (absent xa).elim
      · rfl
      · exact (disjoint_left.mp disjoint xa ((mem_powersetCard.mp ht).1 xt)).elim
    · rintro rfl
      exact ⟨v₀,Or.inr (Or.inl rfl)⟩
  have bound := count_omissions uni bad hz closed M sub omitted
  rwa [Fintype.card_fin,size] at bound

/-- The displayed sum in Claim 5.6(1) counts codes meeting the good set. -/
theorem claim5_6_vandermonde (n g d : ℕ) (room : g≤n-1) :
    (∑ i ∈ range d, g.choose (i+1)*((n-1-g).choose (d-(i+1)))) =
      (n-1).choose d - (n-1-g).choose d := by
  have v := Nat.add_choose_eq g (n-1-g) d
  rw [Nat.add_sub_of_le room,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ'] at v
  simp only [Nat.choose_zero_right,Nat.sub_zero,one_mul] at v
  omega

end
end SmallVC.SingletonCount
