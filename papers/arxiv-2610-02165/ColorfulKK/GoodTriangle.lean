import ColorfulKK.CellPalette

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {A : Type*} [Fintype A]

theorem exists_le_mean (P : Law A) (f : A→ℝ) : ∃a,0<P.mass a ∧ f a≤mean P f := by
  by_contra! bad
  have ex : ∃a,0<P.mass a := by
    by_contra! zero
    have he := sum_le_sum (s:=univ) fun a _=>zero a
    rw [P.total] at he
    norm_num at he
  obtain ⟨a,pa⟩ := ex
  have lt := sum_lt_sum (s:=univ) (f:=fun x=>P.mass x*mean P f) (g:=fun x=>P.mass x*f x)
    (fun x _=>by rcases (P.nonneg x).eq_or_lt with hz|pos
                 · simp [←hz]
                 · exact mul_le_mul_of_nonneg_left (bad x pos).le pos.le)
    ⟨a,mem_univ a,mul_lt_mul_of_pos_left (bad a pa) pa⟩
  rw [←sum_mul,P.total,one_mul] at lt
  exact (lt_irrefl (mean P f)) lt

namespace Triangle
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

def sourcePair := push (extension G P 0) (view (G.vertex 0))
def localPair (a : Ω G) := mixture (fullWeights G P) (fun i=>
  mixture (actualMark G P i a) (fun c=>Stability.iid2 (cellRow G P i a c) (cellRow G P i a c)))
def companionError := 2*sqrt (slack G P/2)/(fullWeights G P).mass 0+sqrt (slack G P/2)
def paletteError := sqrt ((4*((r:ℝ)-2)*((r:ℝ)-1)*slack G P)/2)
def goodError := companionError G P+3*paletteError G P

theorem localPair_law (sym : G.Symmetric P) :
    push (companion G P) (fun z=>(z.1.1,(z.1.2,z.2)))=joint P (localPair G P) := by
  apply law_ext_mean; intro f
  rw [mean_push,companion,mean_mixture,mean_joint]
  let Q (i : Fin 3) (a : Ω G) := mean (actualMark G P i a) (fun c=>
    mean (Stability.iid2 (cellRow G P i a c) (cellRow G P i a c)) (fun yz=>f (a,yz)))
  calc
    _ = mean (fullWeights G P) (fun i=>mean P (Q i)) := by
      apply mean_congr_pos; intro i _
      rw [companion_cells G P sym,mean_mixture,marked_row,mean_joint]
      apply mean_congr_pos; intro a _
      apply mean_congr_pos; intro c _
      change mean (push _ _) _=_
      rw [mean_push]; rfl
    _ = mean P (fun a=>mean (fullWeights G P) (fun i=>Q i a)) := mean_swap ..
    _ = _ := by
      apply mean_congr_pos; intro a _
      rw [localPair,mean_mixture]
      apply mean_congr_pos; intro i _
      rw [mean_mixture]

theorem sourcePair_law : sourcePair G P=joint (push P (G.vertex 0)) (firstRow G P) := by
  have h := refresh_view (extension G P 0) (G.vertex 0)
  rw [extension_old] at h
  exact h

theorem independent_pair_law :
    push (independentCompanion G P) (fun z=>(z.1.1,(z.1.2,z.2)))=joint P (fun _=>sourcePair G P) := by
  apply law_ext_mean; intro f
  simp only [independentCompanion,freshIndependent,sourcePair_law,mean_push,mean_joint]; rfl

theorem triangle_pair_error (hr : 3≤r) (sym : G.Symmetric P) :
    mean P (fun a=>tv (localPair G P a) (sourcePair G P))≤companionError G P := by
  have h := tv_push (companion G P) (independentCompanion G P) (fun z=>(z.1.1,(z.1.2,z.2)))
  rw [localPair_law G P sym,independent_pair_law,tv_common_base] at h
  exact h.trans (lemma6_24 G P hr sym)

theorem choose_triangle (hr : 3≤r) (sym : G.Symmetric P) :
    ∃a,0<P.mass a ∧ tv (localPair G P a) (sourcePair G P)+
        (∑i,tv (actualMark G P i a) (idealMark G hr i a))≤goodError G P := by
  let D (i : Fin 3) (a : Ω G) := tv (actualMark G P i a) (idealMark G hr i a)
  let f (a : Ω G) := tv (localPair G P a) (sourcePair G P)+∑i,D i a
  obtain ⟨a,pa,ba⟩ := exists_le_mean P f
  refine ⟨a,pa,ba.trans ?_⟩
  have pal (i : Fin 3) : mean P (D i)≤paletteError G P := by
    have b := palette_close G P hr sym i
    rw [marked_row,tv_common_base] at b
    exact b
  have split : mean P f=mean P (fun x=>tv (localPair G P x) (sourcePair G P))+∑i,mean P (D i) := by
    simp only [mean,f,mul_add,mul_sum,sum_add_distrib]
    rw [sum_comm (f:=fun (x : Ω G) (i : Fin 3)=>P.mass x*D i x)]
  rw [split,Fin.sum_univ_three]
  unfold goodError
  linarith [triangle_pair_error G P hr sym,pal 0,pal 1,pal 2]

end Triangle
end
end ColorfulKK
