import ColorfulKK.CellWeights
import ColorfulKK.SplitFibers

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real Stability
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem good_mark_positive (hr : 3≤r) (a : Ω G) (i : Fin 3) (c : Mark r) (hc : c∈marks G i a)
    (chosen : tv (localPair G P a) (sourcePair G P)+(∑j,tv (actualMark G P j a) (idealMark G hr j a))≤goodError G P)
    (small : goodError G P<((marks G i a).card:ℝ)⁻¹) : 0<(actualMark G P i a).mass c := by
  by_contra! z
  have zero := le_antisymm z ((actualMark G P i a).nonneg c)
  have gap := (tv_event_max (actualMark G P i a) (idealMark G hr i a)).1 {c}
  simp only [eventMass,sum_singleton,zero,idealMark,uniform_mass,if_pos hc,zero_sub,abs_neg,
    abs_of_nonneg (show 0≤((marks G i a).card:ℝ)⁻¹ by positivity)] at gap
  change _≤tv (actualMark G P i a) (idealMark G hr i a) at gap
  have term := single_le_sum (s:=univ) (f:=fun j=>tv (actualMark G P j a) (idealMark G hr j a))
    (fun _ _=>tv_nonneg ..) (mem_univ i)
  linarith [tv_nonneg (localPair G P a) (sourcePair G P)]

theorem cellRow_subset (a : Ω G) (pa : 0<P.mass a) (sym : G.Symmetric P) (i : Fin 3) (c : Mark r)
    (pos : 0<(actualMark G P i a).mass c) : support (cellRow G P i a c)⊆splitFiber G i a c := by
  obtain ⟨v,tag,pv⟩ := (push_mass_pos_iff ..).mp pos
  have ext : 0<(extension G P i).mass (a,v) := mul_pos pa pv
  obtain ⟨_,x,px,obs,vx⟩ := (resample_pos_iff P (look G i) (G.vertex i) a v).mp ext
  let b := focus G i x
  have zz : focus G i b=x := focus_twice G i x
  have vb : G.vertex 0 b=v := (focus_vertex G i b).symm.trans ((congrArg (G.vertex i) zz).trans vx)
  have bc : look G i a=coarse i (look G 0 b) := obs.trans ((congrArg (look G i) zz.symm).trans (coarse_focus G i b))
  have pb := push_mass_pos_of P (focus G i) px
  change 0<(push P (Ordered.reindex (Equiv.swap 0 i))).mass b at pb
  rw [sym] at pb
  intro y hy
  have eq : decode G i a c=look G 0 b := by rw [←tag,←vb]; exact decode_hit G i a b bc
  rw [←tag,←vb,splitFiber_eq G i a b bc,mem_fiber]
  rw [mem_support] at hy
  change 0<(rowLaw P (look G 0) (G.vertex 0) (decode G i a c)).mass y at hy
  rw [eq] at hy
  obtain ⟨_,x,_,e,ey⟩ := (resample_pos_iff P (look G 0) (G.vertex 0) b y).mp (mul_pos pb hy)
  exact ⟨x,e,ey⟩

end
end ColorfulKK.Triangle
