import BoxDichotomy.Basic
import Mathlib.Data.Fintype.EquivFin

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {D E P : Type*} {V W : P→Type*}

theorem free_congr (B : Family D V) (C : Family E V) (h : ∀ v,Edge B v ↔ Edge C v) (t : ℕ) :
    Free B t ↔ Free C t := by simp only [Free,h]

theorem edgeCount_congr [Fintype P] [∀i,Fintype (V i)] (B : Family D V) (C : Family E V)
    (h : ∀v,Edge B v ↔ Edge C v) : edgeCount B=edgeCount C := by
  unfold edgeCount
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and,h]

theorem free_subfamily (B : Family D V) (C : Family E W) (f : ∀ i,W i ↪ V i) (t : ℕ) (free : Free B t)
    (sub : ∀ v,Edge C v → Edge B (fun i=>f i (v i))) : Free C t := by
  rintro ⟨S,card,complete⟩
  apply free
  refine ⟨fun i=>(S i).map (f i),fun i=>by simpa using card i,?_⟩
  intro u member
  have ex (i : P) := mem_map.mp (member i)
  choose v hv eq using ex
  have same : (fun i=>f i (v i))=u := funext eq
  exact same ▸ sub v (complete v hv)

theorem edgeCount_relabel [Fintype P] [∀i,Fintype (V i)] [∀i,Fintype (W i)] (B : Family D V)
    (e : ∀i,W i ≃ V i) : edgeCount (fun i w=>B i (e i w))=edgeCount B := by
  classical
  let f : (∀i,W i) ≃ (∀i,V i) := Equiv.piCongrRight e
  have h : (univ.filter (Edge (fun i w=>B i (e i w)))).map f.toEmbedding=univ.filter (Edge B) := by
    ext v
    rw [mem_map_equiv]
    simp only [mem_filter,mem_univ,true_and]
    change (∃x,∀i,(B i (e i ((e i).symm (v i)))).Contains x) ↔ _
    simp only [Equiv.apply_symm_apply]
    rfl
  simpa only [card_map,edgeCount] using congrArg Finset.card h

theorem edgeCount_le_z [Fintype D] [Fintype P] [∀i,Fintype (V i)] (B : Family D V)
    {F : P→Finset D} {t : ℕ} (dir : HasDirections B F) (free : Free B t) :
    edgeCount B≤z F (fun i=>Fintype.card (V i)) t := by
  let e (i : P) := (Fintype.equivFin (V i)).symm
  let C : Family D (fun i=>Fin (Fintype.card (V i))) := fun i u=>B i (e i u)
  have dir' : HasDirections C F := fun i u=>dir i (e i u)
  have free' : Free C t := free_subfamily B C (fun i=>(e i).toEmbedding) t free (fun _ h=>h)
  simpa only [C,edgeCount_relabel] using le_z C dir' free'

end
end BoxDichotomy
