import SmallVC.UniformWitness
import Mathlib.Data.Fintype.Powerset

namespace SmallVC
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Section 6 nonstar. Replace the d+1 star members whose outside
parts are d-faces of A by the single member A. -/
def replacementFamily (v : α) (A : Finset α) (d : ℕ) : Finset (Finset α) :=
  insert A ((((univ.erase v).powersetCard d) \ A.powersetCard d).image (insert v))

theorem replacementFamily_spec {v : α} {A : Finset α} {d : ℕ} (va : v∉A)
    (sz : A.card=d+1) (hd : 1 ≤ d) (hn : d+3 ≤ Fintype.card α) :
    let F := replacementFamily v A d
    Uniform F (d+1) ∧ UniformWitness F d ∧ F.card = (Fintype.card α-1).choose d-d ∧
      ∀ c : α, ∃ X∈F, c∉X := by
  let U := (univ : Finset α).erase v
  let L := U.powersetCard d \ A.powersetCard d
  let F := replacementFamily v A d
  have asub : A ⊆ U := fun x hx => mem_erase.mpr ⟨fun e => va (e ▸ hx),mem_univ _⟩
  have data (Z : Finset α) (hZ : Z∈L) : v∉Z ∧ Z.card=d ∧ ¬ Z ⊆ A := by
    obtain ⟨gr,notA⟩ := mem_sdiff.mp hZ
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp gr
    exact ⟨fun hv => notMem_erase v _ (sub hv),eq,fun h => notA (mem_powersetCard.mpr ⟨h,eq⟩)⟩
  have belongs {S : Finset α} : S∈F ↔ S=A ∨ ∃ Z∈L, insert v Z=S := by
    simp only [F,replacementFamily,mem_insert,mem_image,L,U]
  have uniform : Uniform F (d+1) := by
    intro S hS
    rcases belongs.mp hS with rfl|⟨Z,hZ,rfl⟩
    · exact sz
    · rw [card_insert_of_notMem (data Z hZ).1,(data Z hZ).2.1]
  have wit : UniformWitness F d := by
    intro S hS
    rcases belongs.mp hS with eq|⟨Z,hZ,rfl⟩
    · subst S
      obtain ⟨b,hb⟩ := card_pos.mp (show A.card>0 by omega)
      have es : (A.erase b).card=d := by rw [card_erase_of_mem hb,sz]; omega
      refine ⟨A.erase b,⟨erase_subset ..,?_⟩,es⟩
      intro S hS e
      rcases belongs.mp hS with rfl|⟨Z,hZ,rfl⟩
      · have h := e ▸ (mem_inter.mpr ⟨hb,hb⟩)
        exact notMem_erase _ _ h
      · have sub : A.erase b ⊆ Z := by
          intro x hx
          have h := mem_inter.mp (e.symm ▸ hx)
          exact (mem_insert.mp h.2).resolve_left fun eq => va (eq ▸ h.1)
        have zeq := eq_of_subset_of_card_le sub (by rw [es,(data Z hZ).2.1])
        exact (data Z hZ).2.2 (zeq ▸ erase_subset b A)
    · obtain ⟨vz,zc,za⟩ := data Z hZ
      refine ⟨Z,⟨subset_insert ..,?_⟩,zc⟩
      intro S hS e
      rcases belongs.mp hS with rfl|⟨Y,_,rfl⟩
      · exact za (e ▸ inter_subset_right)
      · exact vz (e ▸ mem_inter.mpr ⟨mem_insert_self ..,mem_insert_self ..⟩)
  have apart : A∉L.image (insert v) := by
    rintro h
    obtain ⟨_,_,e⟩ := mem_image.mp h
    exact va (e ▸ mem_insert_self ..)
  have inj : Set.InjOn (fun Z : Finset α => insert v Z) (L : Set (Finset α)) := by
    intro Z hz Y hy eq
    simpa only [erase_insert (data Z hz).1,erase_insert (data Y hy).1] using congrArg (fun W => W.erase v) eq
  have layer : A.powersetCard d ⊆ U.powersetCard d := fun Z hz =>
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hz).1.trans asub,(mem_powersetCard.mp hz).2⟩
  have cap := card_le_card layer
  have uc : U.card = Fintype.card α-1 := by simp [U]
  rw [card_powersetCard,sz,Nat.choose_succ_self_right,card_powersetCard,uc] at cap
  have count : F.card=(Fintype.card α-1).choose d-d := by
    change (insert A (L.image (insert v))).card=_
    rw [card_insert_of_notMem apart,card_image_of_injOn inj]
    dsimp only [L]
    rw [card_sdiff_of_subset layer,card_powersetCard,uc,card_powersetCard,sz,Nat.choose_succ_self_right]
    omega
  refine ⟨uniform,wit,count,?_⟩
  intro c
  by_cases ca : c∈A
  · have smaller : (insert v A).card < (univ : Finset α).card := by
      rw [card_insert_of_notMem va,sz,card_univ]
      omega
    obtain ⟨t,_,out⟩ := exists_mem_notMem_of_card_lt_card smaller
    have ta : t∉A := fun h => out (mem_insert_of_mem h)
    have tv : t≠v := fun e => out (e ▸ mem_insert_self v A)
    have cv : c≠v := fun e => va (e ▸ ca)
    obtain ⟨Z,sub,zsize⟩ := exists_subset_card_eq (s:=A.erase c)
      (show d-1 ≤ (A.erase c).card by rw [card_erase_of_mem ca,sz]; omega)
    have zA := sub.trans (erase_subset c A)
    have tz : t∉Z := fun h => ta (zA h)
    have good : insert t Z ∈ L := by
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (mem_erase.mpr ⟨tv,mem_univ _⟩)
        (zA.trans asub),by rw [card_insert_of_notMem tz,zsize,Nat.sub_add_cancel hd]⟩,?_⟩
      exact fun h => ta ((mem_powersetCard.mp h).1 (mem_insert_self ..))
    refine ⟨insert v (insert t Z),belongs.mpr (Or.inr ⟨_,good,rfl⟩),?_⟩
    simp only [mem_insert,not_or]
    exact ⟨cv,fun e => ta (e ▸ ca),fun h => notMem_erase c A (sub h)⟩
  · exact ⟨A,belongs.mpr (Or.inl rfl),ca⟩

/-- The stability loss for full-size witnesses can be just d, even with
no common vertex. -/
theorem exists_nonstar {n d : ℕ} (hd : 1≤d) (hn : d+3≤n) :
    ∃ F : Finset (Finset (Fin n)), Uniform F (d+1) ∧ UniformWitness F d ∧
      F.card=(n-1).choose d-d ∧ ∀ c : Fin n, ∃ X∈F, c∉X := by
  let v : Fin n := ⟨0,by omega⟩
  have room : d+1 ≤ ((univ : Finset (Fin n)).erase v).card := by
    rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin]
    omega
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq room
  have va : v∉A := fun h => notMem_erase v _ (sub h)
  exact ⟨replacementFamily v A d,by
    simpa only [Fintype.card_fin] using replacementFamily_spec va sz hd (by simpa using hn)⟩

end
end SmallVC
