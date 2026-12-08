import EntropyTuran.Tents.Faces

namespace EntropyTuran.Tents
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {U V : Type*} [DecidableEq U] [Fintype V]

private theorem push_equiv_symm {A B : Type*} [Fintype A] [Fintype B]
    (Q : Law A) (e : A ≃ B) : push (push Q e) e.symm = Q := by
  rw [push_comp]
  apply Law.ext_mass
  intro a
  simp only [push_mass, Function.comp_apply, Equiv.symm_apply_apply]
  rw [sum_eq_single a]
  · simp
  · intro b _ h; simp [h]
  · simp

/-- Glue the law on the earlier vertices to the law on the new partial edge.
Both restrictions of the joint law equal their input laws. -/
theorem attach {B S : Finset U} (sub : B ⊆ S) (v : U) (hv : v ∈ B)
    (P : Law (S.erase v → V)) (Q : Law (B → V))
    (agr : push P (restrict (erase_subset_erase v sub)) = push Q (restrict (erase_subset v B))) :
    ∃ R : Law (S → V),
      push R (restrict (erase_subset v S)) = P ∧ push R (restrict sub) = Q ∧
      nats R = nats P + nats Q - nats (push Q (restrict (erase_subset v B))) := by
  let eb := splitVertex (V:=V) B v hv
  let es := splitVertex (V:=V) S v (sub hv)
  let t := restrict (V:=V) (erase_subset_erase v sub)
  have fst_eq : push (push Q eb) Prod.fst = push Q (restrict (erase_subset v B)) := by rw [push_comp]; rfl
  obtain ⟨R,old,edge,ent⟩ := glue P t (push Q eb) (agr.trans fst_eq.symm)
  refine ⟨push R es.symm,?_,?_,?_⟩
  · rw [push_comp]
    convert old using 2
    funext z
    exact congrArg Prod.fst (es.apply_symm_apply z)
  · calc
      _ = push R (fun z => eb.symm (t z.1,z.2)) := by
        rw [push_comp]
        exact congrArg (push R) (funext (splitVertex_natural sub v hv))
      _ = push (push R (fun z => (t z.1,z.2))) eb.symm := (push_comp ..).symm
      _ = Q := by rw [edge,push_equiv_symm]
  · rw [nats_push_inj _ _ es.symm.injective, ent, nats_push_inj _ _ eb.injective]
    exact congrArg (nats P + nats Q - ·) (congrArg nats agr)

end
end EntropyTuran.Tents
