import ColorfulKK.Classes

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset
open scoped Classical
noncomputable section

private theorem pair_from_rows {A X T : Type*} [Fintype A] [Fintype X] [Fintype T]
    (P : Law A) (t : A→T) (u : A→X) (K : X→Law X)
    (h : ∀ a,rowLaw P t u (t a)=K (u a)) :
    push (resample P t u) (fun z=>(u z.1,z.2))=joint (push P u) K := by
  have eq : (fun a=>rowLaw P t u (t a))=K ∘ u := funext h
  unfold resample
  rw [eq]
  exact joint_observe P u K

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)
theorem first_pair_law (ne : Nonempty (Ω G)) {hr : 3≤r} (E : ExactProperties G (Ordered.law ne) hr) :
    push (extension G (Ordered.law ne) 0) (fun z : Ω G×V=>(G.vertex (d:=3) 0 z.1,z.2))=
      joint (marginal G ne) (cellLaw G ne) :=
  pair_from_rows (Ordered.law ne) (look G 0) (G.vertex (d:=3) 0) (cellLaw G ne) (first_row_eq G ne E)

end
end ColorfulKK.Triangle
