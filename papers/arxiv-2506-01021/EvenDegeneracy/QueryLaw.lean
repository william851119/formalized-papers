import EvenDegeneracy.QueryRows

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I J K Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype Ω]

def rowBits (rows : J → Finset I) (x : I → Bit) (j : J) : Bit := ∑ i∈rows j,x i

/-- The map from natural query labels back to the ordered rows of the layering proof. -/
theorem labelled_uniform {ε : ℝ} (small : ε<1) (P : Law Ω) (f : Ω → J → Bit)
    (e : K ≃ J) (uniform : UniformBits ε (push P (fun o k => f o (e k)))) :
    UniformBits ε (push P f) := by
  have h := uniform_subvector small _ uniform e.symm.toEmbedding
  rw [push_comp] at h
  simpa [Function.comp_def] using h

theorem iid_after_reveal {p : ℝ} (hp : 0≤p) (hq : p≤1) (T : Finset I) (v : T → Bit)
    (live : 0<prob (iidBits p hp hq I) (fun x => inside T x=v))
    (edges : J ↪ I) (clear : ∀ j, edges j∉T) :
    push (condition (iidBits p hp hq I) (fun x => inside T x=v) live)
      (fun x j => x (edges j)) = iidBits p hp hq J := by
  let e : J ↪ {i // i∉T} := ⟨fun j => ⟨edges j,clear j⟩,fun _ _ h => edges.injective (congrArg Subtype.val h)⟩
  change push _ ((fun (z : {i // i∉T} → Bit) j => z (e j)) ∘ outside T)=_
  rw [←push_comp,condition_coordinates,iid_subvector]

/-- Splitting a single parity observation into a known part and the new part
gives the same conditional law as observing the complete vector once. -/
theorem condition_twice (P : Law Ω) (E F H : Ω → Prop) (event : ∀o,H o ↔ F o ∧ E o)
    (live : 0<prob P E) (next : 0<prob (condition P E live) F) :
    ∃ pos : 0<prob P H, condition (condition P E live) F next=condition P H pos := by
  have eq : (fun o => F o ∧ E o)=H := funext (fun o => propext (event o).symm)
  have pr := prob_condition P E F live
  rw [eq] at pr
  have pos : 0<prob P H := by have := (div_pos_iff_of_pos_right live).mp (pr ▸ next); exact this
  refine ⟨pos,Law.ext_mass (fun o => ?_)⟩
  change (if F o then (if E o then P.mass o else 0)/prob P E else 0)/prob (condition P E live) F =
    (if H o then P.mass o else 0)/prob P H
  rw [pr]
  by_cases f : F o <;> by_cases e : E o <;> simp [f,e,event]
  field_simp

def oldRows (fresh : K ↪ J) := (univ : Finset J) \ univ.map fresh

omit [DecidableEq K] in
theorem fresh_out (fresh : K ↪ J) (k : K) : fresh k∉oldRows fresh := by simp [oldRows]

omit [DecidableEq K] in
/-- The fresh queries and all old rows partition the full vector. -/
theorem complete_rows (fresh : K ↪ J) (v : oldRows fresh → Bit) (z : K → Bit) :
    ∃ y : J → Bit, ∀ a : J → Bit, a=y ↔ (∀ k,a (fresh k)=z k) ∧ inside (oldRows fresh) a=v := by
  classical
  let y (j : J) : Bit := if h : ∃k,fresh k=j then z h.choose else v ⟨j,by simpa [oldRows] using h⟩
  have yf (k : K) : y (fresh k)=z k := by
    have h : ∃i,fresh i=fresh k := ⟨k,rfl⟩
    simp only [y,dif_pos h]
    exact congrArg z (fresh.injective h.choose_spec)
  have yo (j : oldRows fresh) : y j=v j := by
    have off : ¬∃k,fresh k=j.val := by
      rintro ⟨k,h⟩
      exact (mem_sdiff.mp j.property).2 (mem_map.mpr ⟨k,mem_univ _,h⟩)
    simp [y,off]
  refine ⟨y,fun a => ⟨fun h => h ▸ ⟨yf,funext yo⟩,?_⟩⟩
  rintro ⟨new,old⟩
  funext j
  by_cases h : ∃k,fresh k=j
  · obtain ⟨k,rfl⟩ := h
    exact (new k).trans (yf k).symm
  · let i : oldRows fresh := ⟨j,by simpa [oldRows] using h⟩
    exact (congrFun old i).trans (yo i).symm

end
end EvenDegeneracy.Random
