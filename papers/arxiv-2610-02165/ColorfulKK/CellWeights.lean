import ColorfulKK.GoodTriangle

namespace ColorfulKK.Triangle
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real Stability
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

instance splitCell_nonempty (a : Ω G) : Nonempty (SplitCell G a) :=
  ⟨⟨0,⟨(none,none),by simp [marks]⟩⟩⟩

def layerWeights (a : Ω G) := push (indexLaw (SplitCell G a)) Sigma.fst

omit [DecidableEq V] in
theorem layer_mass (a : Ω G) (i : Fin 3) :
    (layerWeights G a).mass i=((marks G i a).card:ℝ)/(Fintype.card (SplitCell G a):ℝ) := by
  simp [layerWeights,push_mass,indexLaw,Fintype.sum_sigma,div_eq_mul_inv]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne; simp [ne]
  · simp

theorem layer_close (hr : 3≤r) (sym : G.Symmetric P) (small : slack G P≤1/2) (a : Ω G) :
    tv (fullWeights G P) (layerWeights G a)≤6*slack G P := by
  have h := lemma6_5c G P hr sym small
  have cast : (3:ℝ)≤r := by exact_mod_cast hr
  have R : (r:ℝ)-1≠0 := by linarith
  simp only [tv,Fin.sum_univ_three,layer_mass,marks_card,splitCell_card G hr]
  change (|_-((1:ℕ):ℝ)/(((r-1)^2:ℕ):ℝ)|+|_-((r-2:ℕ):ℝ)/(((r-1)^2:ℕ):ℝ)|+
    |_-(((r-1)*(r-2):ℕ):ℝ)/(((r-1)^2:ℕ):ℝ)|)/2≤_
  push_cast [Nat.cast_sub (show 1≤r by omega),Nat.cast_sub (show 2≤r by omega)]
  change (|_-1/((r:ℝ)-1)^2|+|_-((r:ℝ)-2)/((r:ℝ)-1)^2|+
    |_-(((r:ℝ)-1)*(r-2))/((r:ℝ)-1)^2|)/2≤_
  rw [show (((r:ℝ)-1)*(r-2))/((r:ℝ)-1)^2=(r-2)/(r-1) by field_simp]
  linarith [h.1,h.2.1,h.2.2]

def splitLaws (a : Ω G) (c : SplitCell G a) := cellRow G P c.1 a c.2.1

omit [DecidableEq V] in
theorem uniform_cells {Y : Type*} [Fintype Y] (hr : 3≤r) (a : Ω G) (K : Fin 3→Mark r→Law Y) :
    mixture (indexLaw (SplitCell G a)) (fun c=>K c.1 c.2.1) =
    mixture (layerWeights G a) (fun i=>mixture (idealMark G hr i a) (K i)) := by
  apply Law.ext_mass; intro y
  simp only [mixture_mass,indexLaw,uniform_mass,mem_univ,ite_true,card_univ,Fintype.sum_sigma,
    layer_mass,idealMark]
  apply sum_congr rfl; intro i _
  let S := marks G i a
  have nn : (S.card:ℝ)≠0 := by exact_mod_cast (marks_nonempty G hr i a).card_pos.ne'
  have e : (∑c : Mark r,(if c∈S then (S.card:ℝ)⁻¹ else 0)*(K i c).mass y)=
      (S.card:ℝ)⁻¹*∑c∈S,(K i c).mass y := by
    simp [mul_sum,ite_mul]
  change (∑c : ↥S,(Fintype.card (SplitCell G a):ℝ)⁻¹*(K i c.val).mass y)=_
  rw [←mul_sum,Finset.sum_coe_sort S (fun c=>(K i c).mass y),e]
  field_simp; rfl

theorem lemma6_25_at (hr : 3≤r) (sym : G.Symmetric P) (small : slack G P≤1/2) (a : Ω G)
    (chosen : tv (localPair G P a) (sourcePair G P)+
        (∑i,tv (actualMark G P i a) (idealMark G hr i a))≤goodError G P) :
    tv (sourcePair G P) (modelDiagonal (splitLaws G P a))≤goodError G P+6*slack G P := by
  let K (i : Fin 3) (c : Mark r) := iid2 (cellRow G P i a c) (cellRow G P i a c)
  let w := fullWeights G P
  let E (i : Fin 3) := tv (actualMark G P i a) (idealMark G hr i a)
  have per (i : Fin 3) : tv (mixture (actualMark G P i a) (K i)) (mixture (idealMark G hr i a) (K i))≤E i :=
    (tv_push _ _ Prod.snd).trans (tv_common_kernel _ _ _).le
  have weighted := sum_le_sum (s:=univ) (fun i _=>
    (mul_le_mul_of_nonneg_left (per i) (w.nonneg i)).trans (mul_le_of_le_one_left (tv_nonneg ..) (w.mass_le_one i)))
  have step := tv_mixtures w (layerWeights G a) (fun i=>mixture (actualMark G P i a) (K i))
    (fun i=>mixture (idealMark G hr i a) (K i))
  have model := uniform_cells G hr a K
  change modelDiagonal (splitLaws G P a)=_ at model
  rw [←model] at step
  have out := tv_triangle (sourcePair G P) (localPair G P a) (modelDiagonal (splitLaws G P a))
  rw [tv_symm (sourcePair G P) (localPair G P a)] at out
  have est : tv (localPair G P a) (modelDiagonal (splitLaws G P a)) ≤ (∑i,E i)+6*slack G P :=
    step.trans (add_le_add weighted (layer_close G P hr sym small a))
  change tv _ _+(∑i,E i)≤_ at chosen
  linarith

end
end ColorfulKK.Triangle
