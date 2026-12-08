import EvenDegeneracy.ConditionalMask
import EvenDegeneracy.PairedSides
import EvenDegeneracy.UWLayering

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem iid_reindex (p : ℝ) (hp : 0≤p) (hq : p≤1) (e : J ≃ I) :
    push (iidBits p hp hq I) (fun x j => x (e j)) = iidBits p hp hq J := by
  classical
  apply Law.ext_mass
  intro y
  rw [push_mass]
  have eq (x : I → Bit) : (fun j => x (e j))=y ↔ x=fun i => y (e.symm i) := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (e.symm i)
    · rintro rfl
      simp
  simp only [eq,sum_ite_eq',mem_univ,if_true,iidBits]
  exact e.symm.prod_comp (fun j => bitMass p (y j))

theorem iid_subvector (p : ℝ) (hp : 0≤p) (hq : p≤1) (e : J ↪ I) :
    push (iidBits p hp hq I) (fun x j => x (e j)) = iidBits p hp hq J := by
  let S := univ.map e
  let eq : J ≃ S := Equiv.ofBijective (fun j => ⟨e j,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩) (by
    constructor
    · intro a b h; exact e.injective (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩; obtain ⟨j,_,rfl⟩ := mem_map.mp hi; exact ⟨j,rfl⟩)
  change push (iidBits p hp hq I) ((fun (x : S → Bit) j => x (eq j)) ∘ inside S)=_
  rw [←push_comp,iid_inside,iid_reindex]

theorem uniform_subvector {ε : ℝ} (small : ε<1) (P : Law (I → Bit)) (uniform : UniformBits ε P)
    (e : J ↪ I) : UniformBits ε (push P (fun x j => x (e j))) := by
  have hc := (uniform_iff_close_fair small P).mp uniform
  have project := close_map small hc (fun x j => x (e j))
  rw [iid_subvector] at project
  exact (uniform_iff_close_fair small _).mpr project

theorem conditional_fresh_vector {ε : ℝ} (small : ε<1/2) (P : Law Ω) (rows : Ω → I → Bit)
    (uniform : UniformBits ε (push P rows)) (old : Finset I) (value : old → Bit)
    (live : 0<prob P (fun o => inside old (rows o)=value)) (fresh : J ↪ {i // i∉old}) :
    UniformBits (2*ε) (push (condition P (fun o => inside old (rows o)=value) live)
      (fun o j => rows o (fresh j).val)) := by
  let projection (z : I → Bit) := outside old z
  let event (z : I → Bit) := inside old z=value
  have pos : 0<prob (push P rows) event := by rw [prob_after_push]; exact live
  have bound := fresh_rows_uniform small (push P rows) uniform old value pos
  have sub := uniform_subvector (by linarith) _ bound fresh
  rw [push_comp] at sub
  have eq := push_condition_on P rows event live
  rw [←eq,push_comp] at sub
  exact sub

end
end EvenDegeneracy.Random

namespace EvenDegeneracy.UW.Grid
open Finset Real Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N Q : ℕ}

/-- Claims 4.8 and 4.9. The rows are indexed by their actual pivot or block
visit. All individual edges fixed in the history are outside Σ. -/
theorem parity_queries (D : Grid V s N Q) (P : Finset V) (disj : Disjoint P D.W)
    (full : D.Index P → Finset (Pair V)) (restricted : ∀ i, full i ∩ D.sigma = D.sourceRow P i)
    {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (small : (Fintype.card (D.Index P):ℝ)*exp (-2*D.eta*pStar p)<1/2)
    (E : (↑((univ : Finset (Pair V)) \ D.sigma) → Bit) → Prop)
    (live : 0<prob (iidBits p hp hq (Pair V)) (fun x => E (Random.inside (univ \ D.sigma) x))) :
    ∃ e : Fin (Fintype.card (D.Index P)) ≃ D.Index P,
      let L := condition (iidBits p hp hq (Pair V)) (fun x => E (Random.inside (univ \ D.sigma) x)) live
      let ε := (Fintype.card (D.Index P):ℝ)*exp (-2*D.eta*pStar p)
      UniformBits ε (push L (parityVector (fun j => full (e j)))) ∧
        ∀ v, ∀ pos : 0<prob L (fun x => parityVector (fun j => full (e j)) x=v),
          Affected (2*ε) L (Random.inside (univ \ D.sigma)) (fun x => parityVector (fun j => full (e j)) x=v) pos := by
  obtain ⟨e,transformed⟩ := D.lemma4_4 P disj
  refine ⟨e,conditional_mask_rows hp hq _ _ ?_ small E live⟩
  have equal (j) : full (e j) \ (univ \ D.sigma) = D.sourceRow P (e j) := by
    rw [←restricted]
    ext i
    simp
  simpa only [equal] using transformed

end
end EvenDegeneracy.UW.Grid
