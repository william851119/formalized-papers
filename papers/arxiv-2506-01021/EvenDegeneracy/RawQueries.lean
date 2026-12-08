import EvenDegeneracy.QueryLaw
import EvenDegeneracy.HelperProbability

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- Keep the order used for the layering argument private to that argument.
The result uses the original query names and the actual raw edge observations. -/
theorem raw_query_law {p η : ℝ} (hp : 0≤p) (hq : p≤1) (T raw : Finset I) (sub : raw⊆T)
    (rows : J → Finset I)
    (layer : ∃ e : Fin (Fintype.card J) ≃ J, Transformed η (fun j => rows (e j) \ T))
    (small : (Fintype.card J:ℝ)*exp (-2*η*pStar p)<1/2)
    (v : raw → Bit) (live : 0<prob (iidBits p hp hq I) (fun x => inside raw x=v)) :
    let Q := condition (iidBits p hp hq I) (fun x => inside raw x=v) live
    let ε := (Fintype.card J:ℝ)*exp (-2*η*pStar p)
    UniformBits ε (push Q (rowBits rows)) ∧
      ∀ y, ∀ pos : 0<prob Q (fun x => rowBits rows x=y),
        Affected (2*ε) Q (inside T) (fun x => rowBits rows x=y) pos := by
  obtain ⟨e,cert⟩ := layer
  let E (z : T → Bit) := (fun j : raw => z ⟨j,sub j.property⟩)=v
  obtain ⟨unif,aff⟩ := conditional_mask_rows hp hq T (fun j => rows (e j)) cert small E live
  refine ⟨labelled_uniform (by linarith) _ _ e unif,?_⟩
  intro y pos
  have eq : (fun x => parityVector (fun j => rows (e j)) x=(fun j => y (e j))) =
      (fun x => rowBits rows x=y) := by
    funext x
    apply propext
    constructor
    · intro h
      funext j
      simpa [parityVector,rowBits] using congrFun h (e.symm j)
    · exact fun h => funext (fun j => congrFun h (e j))
  have base : (fun x => E (inside T x))=(fun x => inside raw x=v) := rfl
  simpa only [eq,base] using aff (fun j => y (e j)) (eq.symm ▸ pos)

/-- Apply 4.9 after fixing the old rows of Γ and the pivot parity. The new rows
are exactly the candidate parities. Tested edges lie outside the stored raw
data and outside the mask, so the comparison edge law is an iid p-graph. -/
theorem raw_helper_bound {p ε : ℝ} (hp : 0≤p) (hq : p≤1) (small : ε<1/2)
    (T raw : Finset I) (rawValue : raw → Bit)
    (live : 0<prob (iidBits p hp hq I) (fun x => inside raw x=rawValue))
    (rows : J → Finset I) (fresh : K ↪ J) (edges : K ↪ I)
    (available : ∀ k,edges k∈T) (unseen : ∀ k,edges k∉raw)
    (value : oldRows fresh → Bit)
    (unif : UniformBits ε (push (condition (iidBits p hp hq I) (fun x => inside raw x=rawValue) live)
      (rowBits rows)))
    (aff : ∀ y, ∀ pos : 0<prob (condition (iidBits p hp hq I) (fun x => inside raw x=rawValue) live)
      (fun x => rowBits rows x=y), Affected (2*ε)
        (condition (iidBits p hp hq I) (fun x => inside raw x=rawValue) live)
        (inside T) (fun x => rowBits rows x=y) pos)
    (oldLive : 0<prob (condition (iidBits p hp hq I) (fun x => inside raw x=rawValue) live)
      (fun x => inside (oldRows fresh) (rowBits rows x)=value)) :
    let Q := condition (iidBits p hp hq I) (fun x => inside raw x=rawValue) live
    let L := condition Q (fun x => inside (oldRows fresh) (rowBits rows x)=value) oldLive
    prob L (fun x => NoHelper (fun k => rowBits rows x (fresh k)) (fun k => x (edges k))) ≤
      ((1-2*ε)⁻¹*(1-2*ε)⁻¹)*(1-p/2)^Fintype.card K := by
  let Q := condition (iidBits p hp hq I) (fun x => inside raw x=rawValue) live
  let E (x : I → Bit) := inside (oldRows fresh) (rowBits rows x)=value
  let L := condition Q E oldLive
  let f : K ↪ {j // j∉oldRows fresh} := ⟨fun k => ⟨fresh k,fresh_out fresh k⟩,
    fun _ _ h => fresh.injective (congrArg Subtype.val h)⟩
  apply helper_failure_bound L _ _ hp hq (by linarith : 2*ε<1) (by linarith : 2*ε<1)
    (conditional_fresh_vector small Q (rowBits rows) unif (oldRows fresh) value oldLive f)
  intro z next
  obtain ⟨y,eq⟩ := complete_rows fresh value z
  let F (x : I → Bit) := (fun k => rowBits rows x (fresh k))=z
  have whole (x) : rowBits rows x=y ↔ F x ∧ E x := by
    rw [eq]
    exact and_congr ⟨funext,congrFun⟩ Iff.rfl
  obtain ⟨pos,cond⟩ := condition_twice Q E F _ whole oldLive next
  change Close _ (push (condition (condition Q E oldLive) F next) _) _
  rw [cond]
  let project (u : T → Bit) (k : K) := u ⟨edges k,available k⟩
  have close := close_map (by linarith) (aff y pos) project
  simp only [push_comp] at close
  change Close _ _ (push Q (fun x k => x (edges k))) at close
  rwa [iid_after_reveal hp hq raw rawValue live edges unseen] at close

end
end EvenDegeneracy.Random
