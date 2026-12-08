import ColorfulKK.TriangleRefresh
import ColorfulKK.ReverseSampling
import ColorfulKK.PaletteUniform

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

def focus (i : Fin 3) : Ω G→Ω G := Ordered.reindex (Equiv.swap 0 i)
omit [DecidableEq V] in
theorem focus_vertex (i : Fin 3) (a : Ω G) : G.vertex i (focus G i a)=G.vertex 0 a := by
  change Ordered.tuple (Ordered.reindex _ _) i=_
  rw [Ordered.reindex_tuple,Equiv.swap_apply_right]; rfl

def firstRow := rowLaw (extension G P 0) (G.vertex 0 ∘ Prod.fst) Prod.snd
def reverseOld (i : Fin 3) (b : Ω G) := rowLaw P (look G i) id (look G i (focus G i b))
def companionPart (i : Fin 3) := appendOld (extension G P 0) (reverseOld G P i) (G.vertex 0)
def companion := mixture (fullWeights G P) (companionPart G P)
def independentCompanion := joint (freshIndependent G P) (fun z=>firstRow G P z.2)

theorem reverse_pair (sym : G.Symmetric P) (i : Fin 3) :
    push (joint P (reverseOld G P i)) (fun z=>(z.2,G.vertex 0 z.1))=extension G P i := by
  let c := look G i
  change push (joint P (fun b=>rowLaw P c id (c (focus G i b)))) _=resample P c (G.vertex i)
  simpa only [focus_vertex] using push_draw_relabel P c (G.vertex i) (focus G i) (sym _)

theorem branch_comparison (hr : 3≤r) (sym : G.Symmetric P) (i : Fin 3) :
    tv (companionPart G P i) (joint (extension G P i) (fun z=>firstRow G P z.2))≤
      2*sqrt (slack G P/2)/(fullWeights G P).mass 0 := by
  let M := extension G P 0
  have rep : refresh M (G.vertex 0)=joint P (firstRow G P ∘ G.vertex 0) := by
    unfold refresh; rw [extension_old]; rfl
  have cmp := appendOld_contraction M (refresh M (G.vertex 0)) (reverseOld G P i) (G.vertex 0)
  rw [rep,appendOld_vertex,reverse_pair G P sym] at cmp
  rw [←rep] at cmp
  exact cmp.trans (lemma6_23 G P hr sym)

private theorem sum_joint_right {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    (w : Law I) (B : I→Law X) (K : X→Law Y) :
    mixture w (fun i=>joint (B i) K)=joint (mixture w B) K := by
  apply Law.ext_mass; rintro ⟨x,y⟩
  simp only [mixture_mass,joint,sum_mul,mul_assoc]

/-- Resample the old triangle from the full triangle centered at the new
vertex. This common reverse kernel keeps the incident colors that were
observed at its replacement step. -/
theorem lemma6_24 (hr : 3≤r) (sym : G.Symmetric P) :
    tv (companion G P) (independentCompanion G P)≤
      2*sqrt (slack G P/2)/(fullWeights G P).mass 0+sqrt (slack G P/2) := by
  let K (z : Ω G×V) := firstRow G P z.2
  let w := fullWeights G P
  have comp := tv_mixtures w w (companionPart G P) (fun i=>joint (extension G P i) K)
  rw [sum_joint_right] at comp
  simp only [tv_self,add_zero] at comp
  have total := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (branch_comparison G P hr sym i) (w.nonneg i))
  rw [←sum_mul,w.total,one_mul] at total
  have step : tv (companion G P) (joint (fullMix G P) K)≤_ := comp.trans total
  have t := tv_triangle (companion G P) (joint (fullMix G P) K) (joint (freshIndependent G P) K)
  rw [tv_common_kernel] at t
  exact t.trans (add_le_add step (full_close G P hr sym))

end
end ColorfulKK.Triangle
