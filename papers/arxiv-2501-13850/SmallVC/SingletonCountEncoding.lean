import SmallVC.UniformWitness
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Basic

namespace SmallVC.SingletonCount
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

def hitFamily (F : Finset (Finset α)) (G : Finset α) : Finset (Finset α) :=
  F.filter fun A => (A∩G).Nonempty

/-- A representative terminal determined by the good vertices in a set. -/
def terminal (b : α→α) (z : α) (S : Finset α) : α :=
  if h : S.Nonempty then b h.choose else z

theorem terminal_spec {A G : Finset α} {b : α→α} {z : α}
    (hit : (A∩G).Nonempty) : ∃ a∈A, a∈G ∧ terminal b z (A∩G)=b a := by
  obtain ⟨ha,hg⟩ := mem_inter.mp hit.choose_spec
  exact ⟨hit.choose,ha,hg,by simp [terminal,hit]⟩

/-- Remove the selected terminal and identify its complement with that of z. -/
def encode (G : Finset α) (b : α→α) (z : α) (A : Finset α) : Finset α :=
  let t := terminal b z (A∩G)
  (A.erase t).map (Equiv.swap t z).toEmbedding

theorem mem_encode {A G : Finset α} {b : α→α} {z x : α} :
    x∈encode G b z A ↔
      Equiv.swap (terminal b z (A∩G)) z x ∈ A.erase (terminal b z (A∩G)) := by
  simp only [encode,mem_map_equiv,Equiv.symm_swap]

theorem encode_inter {A G : Finset α} {b : α→α} {z : α}
    (bad : ∀ a∈G, b a∉G) (hz : z∉G) (hit : (A∩G).Nonempty) :
    encode G b z A ∩ G = A∩G := by
  obtain ⟨a,_,ag,tt⟩ := terminal_spec (b:=b) (z:=z) hit
  ext x
  by_cases xg : x∈G
  · have xt : x ≠ terminal b z (A∩G) := by rw [tt]; rintro rfl; exact bad a ag xg
    have xz : x ≠ z := fun e => hz (e ▸ xg)
    simp [xg,mem_encode,Equiv.swap_apply_of_ne_of_ne xt xz,xt]
  · simp [xg]

variable [Fintype α]

def target (G : Finset α) (z : α) (d : ℕ) : Finset (Finset α) :=
  ((univ.erase z).powersetCard d) \ (((univ.erase z)\G).powersetCard d)

theorem target_mem {G A : Finset α} {z : α} {d : ℕ} :
    A∈target G z d ↔ A.card=d ∧ z∉A ∧ (A∩G).Nonempty := by
  constructor
  · intro m
    obtain ⟨am,not⟩ := mem_sdiff.mp m
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp am
    refine ⟨sz,fun zA => (mem_erase.mp (sub zA)).1 rfl,?_⟩
    by_contra empty
    exact not (mem_powersetCard.mpr ⟨fun x xA => mem_sdiff.mpr
      ⟨sub xA,fun xg => empty ⟨x,mem_inter.mpr ⟨xA,xg⟩⟩⟩,sz⟩)
  · rintro ⟨sz,zA,x,m⟩
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨fun y hy => mem_erase.mpr
      ⟨fun e => zA (e ▸ hy),mem_univ _⟩,sz⟩,?_⟩
    intro sub
    exact (mem_sdiff.mp ((mem_powersetCard.mp sub).1 (mem_inter.mp m).1)).2 (mem_inter.mp m).2

theorem target_size {G : Finset α} {z : α} (hz : z∉G) (d : ℕ) :
    (target G z d).card + (Fintype.card α-1-G.card).choose d =
      (Fintype.card α-1).choose d := by
  have sub : G⊆univ.erase z := fun x h => mem_erase.mpr ⟨fun e => hz (e ▸ h),mem_univ _⟩
  have psub : ((univ.erase z)\G).powersetCard d ⊆ (univ.erase z).powersetCard d := by
    intro A h
    obtain ⟨s,sz⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨s.trans sdiff_subset,sz⟩
  have e := card_sdiff_add_card_eq_card psub
  simpa [target,card_powersetCard,card_sdiff_of_subset sub] using e

theorem encode_spec {F : Finset (Finset α)} {G : Finset α} {b : α→α} {d : ℕ} {z : α}
    (uni : Uniform F (d+1)) (bad : ∀ a∈G,b a∉G) (hz : z∉G)
    (closed : ∀ A∈F, ∀ a∈A, a∈G → b a∈A) :
    (∀ A∈hitFamily F G, encode G b z A∈target G z d) ∧
      Set.InjOn (encode G b z) (hitFamily F G) := by
  have term {A} (m : A∈hitFamily F G) : terminal b z (A∩G)∈A := by
    obtain ⟨a,ha,hg,tt⟩ := terminal_spec (b:=b) (z:=z) (mem_filter.mp m).2
    rw [tt]; exact closed A (mem_filter.mp m).1 a ha hg
  constructor
  · intro A ha
    apply target_mem.mpr
    refine ⟨?_,?_,?_⟩
    · simp only [encode,card_map,card_erase_of_mem (term ha),uni A (mem_filter.mp ha).1,Nat.add_sub_cancel]
    · simp [mem_encode]
    · rw [encode_inter bad hz (mem_filter.mp ha).2]; exact (mem_filter.mp ha).2
  · intro A ha C hc eq
    have same : A∩G=C∩G := by
      rw [← encode_inter (b:=b) (z:=z) bad hz (mem_filter.mp ha).2,
        eq,encode_inter bad hz (mem_filter.mp hc).2]
    simp only [encode,same] at eq
    have erase := map_injective _ eq
    have tA := term ha
    rw [same] at tA
    rw [← insert_erase tA,erase,insert_erase (term hc)]

/-- The number of encoded sets plus any disjoint family of impossible codes. -/
theorem count_omissions {F : Finset (Finset α)} {G : Finset α} {b : α→α} {z : α} {d : ℕ}
    (uni : Uniform F (d+1)) (bad : ∀ a∈G,b a∉G) (hz : z∉G)
    (closed : ∀ A∈F, ∀ a∈A, a∈G → b a∈A)
    (M : Finset (Finset α)) (sub : M⊆target G z d)
    (omitted : ∀ A∈hitFamily F G, encode G b z A∉M) :
    (hitFamily F G).card + (Fintype.card α-1-G.card).choose d + M.card ≤
      (Fintype.card α-1).choose d := by
  obtain ⟨mem,inj⟩ := encode_spec uni bad hz closed
  have bound := card_le_card_of_injOn (encode G b z)
    (show ∀ A∈hitFamily F G, encode G b z A ∈ target G z d \ M from
      fun A h => mem_sdiff.mpr ⟨mem A h,omitted A h⟩) inj
  have split := card_sdiff_add_card_eq_card sub
  have room := target_size hz d
  omega

/-- Claim 5.6(1), after evaluating the Vandermonde sum. -/
theorem claim5_6_one {n d : ℕ} {F : Finset (Finset (Fin n))} {G : Finset (Fin n)}
    {b : Fin n→Fin n} (uni : Uniform F (d+1)) (bad : ∀ a∈G,b a∉G)
    (closed : ∀ A∈F, ∀ a∈A, a∈G → b a∈A) :
    (hitFamily F G).card + (n-1-G.card).choose d ≤ (n-1).choose d := by
  rcases G.eq_empty_or_nonempty with rfl|⟨a,ag⟩
  · simp [hitFamily]
  · simpa using count_omissions uni bad (bad a ag) closed ∅ (empty_subset _)
      (fun _ _ => notMem_empty _)

end
end SmallVC.SingletonCount
