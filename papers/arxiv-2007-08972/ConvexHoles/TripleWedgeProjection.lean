import ConvexHoles.TripleWedgeSigns

namespace ConvexHoles
open scoped Classical
noncomputable section

/-- Sorting by a linear functional gives the usual four-point packets.
Complete the functional to an oriented coordinate frame, so all the signs
remain the signs in the original plane. -/
theorem projected_packet {a b c d : Space 2} (h : Space 2 →ₗ[ℝ] ℝ)
    (ab : h a<h b) (bc : h b<h c) (cd : h c<h d) :
    PacketAllowed (tripleSign a b c) (tripleSign a b d) (tripleSign a c d) (tripleSign b c d) := by
  let q (i : Fin 2) : Space 2 := EuclideanSpace.single i 1
  let U := h (q 0)
  let V := h (q 1)
  have rep (p : Space 2) : h p=p 0*U+p 1*V := by
    have e : p=p 0 • q 0+p 1 • q 1 := by
      ext i
      fin_cases i <;> simp [q,EuclideanSpace.single_apply]
    conv_lhs => rw [e,map_add,map_smul,map_smul]
    rfl
  have pos : 0<U^2+V^2 := by
    by_cases u : U=0
    · have v : V≠0 := by intro eq; simpa [rep a,rep b,u,eq] using ab
      simpa [u] using sq_pos_of_ne_zero v
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero u) (sq_nonneg V)
  let T (p : Space 2) : Space 2 := WithLp.toLp 2 ![h p,U*p 1-V*p 0]
  have scale (p r s : Space 2) :
      planarOrientation (T p) (T r) (T s)=(U^2+V^2)*planarOrientation p r s := by
    change (h r-h p)*((U*s 1-V*s 0)-(U*p 1-V*p 0))-
      ((U*r 1-V*r 0)-(U*p 1-V*p 0))*(h s-h p)=_
    rw [rep p,rep r,rep s]
    unfold planarOrientation
    ring
  have sign (p r s : Space 2) : tripleSign (T p) (T r) (T s)=tripleSign p r s := by
    simp only [tripleSign,scale,mul_pos_iff_of_pos_left pos]
  simpa only [sign] using signature_packet (a:=T a) (b:=T b) (c:=T c) (d:=T d) ab bc cd

end
end ConvexHoles
