import ColorfulKK.PlaneTriangles
import ColorfulKK.FieldPlane
import ColorfulKK.ProjectiveAffine

namespace ColorfulKK
open CliquePowers Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

theorem plane_sharp_squared (G : Graph V r) (h : G.PlaneColoring) (b : ℕ) :
    let H := Clique.blowup G b
    9*r*(H.cliques 3).card^2=2*(r-2)*(H.cliques 2).card^3 := by
  dsimp only
  rw [Clique.blowup_count,Clique.blowup_count]
  obtain ⟨ec,tc⟩ := h.edge_triangle_counts
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h.colors
  have diff : (3+n-1)^2-1=n^2+4*n+3 := by
    rw [show 3+n-1=n+2 by omega]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [diff,show 3+n-1=n+2 by omega] at ec tc
  rw [show 3+n-2=n+1 by omega] at tc ⊢
  have m_eq : ((G.cliques 2).card:ℝ)=(n+2:ℝ)^2*(n^2+4*n+3)/2 := by
    have cast : (2:ℝ)*(G.cliques 2).card=(n+2:ℝ)^2*(n^2+4*n+3) := by exact_mod_cast ec
    linarith
  have t_eq : ((G.cliques 3).card:ℝ)=(n+2:ℝ)^2*(n^2+4*n+3)*((n+2)*(n+1))/6 := by
    have cast : (6:ℝ)*(G.cliques 3).card=(n+2:ℝ)^2*(n^2+4*n+3)*((n+2)*(n+1)) := by exact_mod_cast tc
    linarith
  apply Nat.cast_injective (R:=ℝ)
  push_cast
  rw [m_eq,t_eq]
  ring

theorem plane_sharp (G : Graph V r) (h : G.PlaneColoring) (b : ℕ) :
    let H := Clique.blowup G b
    ((H.cliques 3).card:ℝ)=sqrt (2*((r:ℝ)-2)/(9*r))*((H.cliques 2).card:ℝ)^(3/2:ℝ) := by
  let H := Clique.blowup G b
  have r3 : 3≤(r:ℝ) := by exact_mod_cast h.colors
  have eq : 9*(r:ℝ)*((H.cliques 3).card:ℝ)^2=2*((r:ℝ)-2)*((H.cliques 2).card:ℝ)^3 := by
    have raw := plane_sharp_squared G h b
    dsimp only at raw
    have cast : 9*(r:ℝ)*((H.cliques 3).card:ℝ)^2=2*((r-2:ℕ):ℝ)*((H.cliques 2).card:ℝ)^3 := by exact_mod_cast raw
    simpa only [Nat.cast_sub (show 2≤r by have := h.colors; omega),Nat.cast_ofNat] using cast
  have powEq : (((H.cliques 2).card:ℝ)^(3/2:ℝ))^2=((H.cliques 2).card:ℝ)^3 := by
    rw [←rpow_natCast,←rpow_mul (Nat.cast_nonneg _)]; norm_num
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  change _=(sqrt (2*((r:ℝ)-2)/(9*r))*((H.cliques 2).card:ℝ)^(3/2:ℝ))^2
  rw [mul_pow,sq_sqrt (div_nonneg (by linarith) (by positivity)),powEq,div_mul_eq_mul_div,
    eq_div_iff (by positivity : (9:ℝ)*r≠0)]
  linarith only [eq]

theorem projective_sharp {P : Type*} [Fintype P] {q : ℕ} (D : ProjectiveIncidence P q)
    (inf : Finset P) (hi : inf∈D.lines) (b : ℕ) :
    let G := Clique.blowup (D.affineGraph inf hi) b
    ((G.cliques 3).card:ℝ)=sqrt (2*((q:ℝ)-1)/(9*((q:ℝ)+1)))*((G.cliques 2).card:ℝ)^(3/2:ℝ) := by
  have h := plane_sharp _ ((D.affineGraph inf hi).lemma6_4 (D.affine_lineModel inf hi).planeCounts) b
  simpa only [Nat.cast_add_one,show (q:ℝ)+1-2=q-1 by ring] using h

theorem field_sharp (K : Type*) [Field K] [Fintype K] (b : ℕ) :
    let G := Clique.blowup (FieldPlane.graph K) b
    ((G.cliques 3).card:ℝ)=sqrt (2*((Fintype.card K:ℝ)-1)/(9*((Fintype.card K:ℝ)+1)))*((G.cliques 2).card:ℝ)^(3/2:ℝ) := by
  simpa only [Nat.cast_add_one,show (Fintype.card K:ℝ)+1-2=Fintype.card K-1 by ring] using
    plane_sharp _ (FieldPlane.planeColoring K) b

end
end ColorfulKK
