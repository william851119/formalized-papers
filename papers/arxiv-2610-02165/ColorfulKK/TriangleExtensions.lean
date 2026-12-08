import ColorfulKK.Triangle
import ColorfulKK.Resampling

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def extension (P : Law (Ω G)) (i : Fin 3) := resample P (look G i) (G.vertex i)

theorem extension_entropy {P : Law (Ω G)} (h : G.Symmetric P) (i : Fin 3) :
    nats (extension G P i)=nats P+h3 G P-colorInfo G P i := by
  rw [extension,resample_entropy,←given_rest_eq G h i,given_rest]
  have inj : Function.Injective (fun a : Ω G=>(look G i a,G.vertex i a)) := by
    intro x y e
    have obs : look G i x=look G i y := congrArg Prod.fst e
    have hr : rest G i x=rest G i y := congrArg Prod.fst obs
    have hv : G.vertex i x=G.vertex i y := congrArg Prod.snd e
    exact rest_joint_injective G i (Prod.ext hr hv)
  rw [given,nats_push_inj _ _ inj,colorInfo,given]
  change _=_+(nats P-_)-(nats (push P (look G i))-_)
  ring

theorem extension_old (P : Law (Ω G)) (i : Fin 3) :
    push (extension G P i) Prod.fst=P := resample_old ..

theorem extension_vertex {P : Law (Ω G)} (h : G.Symmetric P) (i : Fin 3) :
    push (extension G P i) Prod.snd=push P (G.vertex 0) :=
  (resample_marginal ..).trans (EntropyTuran.Spectral.marginal_eq h i 0)

def Candidate (i : Fin 3) (a : Ω G) (u : V) : Prop :=
  ∃x : Ω G, look G i a=look G i x ∧ G.vertex i x=u

theorem extension_candidate (P : Law (Ω G)) (i : Fin 3) (a : Ω G) (u : V)
    (pos : 0<(extension G P i).mass (a,u)) : Candidate G i a u := by
  obtain ⟨_,x,_,hx,hu⟩ := (resample_pos_iff ..).mp pos
  exact ⟨x,hx,hu⟩

omit [DecidableEq V] in
private theorem first {a : Ω G} {u : V} (h : Candidate G 0 a u) :
    G.color u (G.vertex 1 a)=G.edgeColor 0 1 a ∧
      G.color u (G.vertex 2 a)=G.edgeColor 0 2 a := by
  obtain ⟨x,e,rfl⟩ := h
  have hr : G.pair 1 2 a=G.pair 1 2 x := congrArg Prod.fst e
  have hc : (G.edgeColor 0 1 a,G.edgeColor 0 2 a)=(G.edgeColor 0 1 x,G.edgeColor 0 2 x) :=
    congrArg Prod.snd e
  exact ⟨(congrArg (G.color (G.vertex 0 x)) (congrArg Prod.fst hr)).trans (congrArg Prod.fst hc).symm,
    (congrArg (G.color (G.vertex 0 x)) (congrArg Prod.snd hr)).trans (congrArg Prod.snd hc).symm⟩

omit [DecidableEq V] in
private theorem second {a : Ω G} {u : V} (h : Candidate G 1 a u) :
    G.color (G.vertex 0 a) u=G.edgeColor 0 1 a ∧ G.color u (G.vertex 2 a)≠G.edgeColor 0 2 a := by
  obtain ⟨x,e,rfl⟩ := h
  have hr : G.pair 0 2 a=G.pair 0 2 x := congrArg Prod.fst e
  have ueq : G.vertex 0 a=G.vertex 0 x := congrArg Prod.fst hr
  have veq : G.vertex 2 a=G.vertex 2 x := congrArg Prod.snd hr
  have ceq : G.edgeColor 0 1 a=G.edgeColor 0 1 x := congrArg Prod.fst (congrArg Prod.snd e)
  refine ⟨?_,?_⟩
  · rw [ueq]; exact ceq.symm
  · rw [Graph.edgeColor,ueq,veq,G.symm (G.vertex 1 x),G.symm (G.vertex 0 x)]
    exact G.proper_at x (by decide) (by decide) (by decide)

omit [DecidableEq V] in
private theorem third {a : Ω G} {u : V} (h : Candidate G 2 a u) :
    G.color u (G.vertex 1 a)≠G.edgeColor 0 1 a ∧ G.color (G.vertex 0 a) u≠G.edgeColor 0 1 a := by
  obtain ⟨x,e,rfl⟩ := h
  have hr : G.pair 0 1 a=G.pair 0 1 x := congrArg Prod.fst e
  have ueq : G.vertex 0 a=G.vertex 0 x := congrArg Prod.fst hr
  have veq : G.vertex 1 a=G.vertex 1 x := congrArg Prod.snd hr
  rw [Graph.edgeColor,ueq,veq]
  constructor
  · rw [G.symm (G.vertex 2 x),G.symm (G.vertex 0 x)]
    exact G.proper_at x (by decide) (by decide) (by decide)
  · exact G.proper_at x (by decide) (by decide) (by decide)

omit [DecidableEq V] in
theorem candidate_unique (i j : Fin 3) (a : Ω G) (u : V)
    (hi : Candidate G i a u) (hj : Candidate G j a u) : i=j := by
  have d01 (x : Candidate G 0 a u) (y : Candidate G 1 a u) := (second G y).2 (first G x).2
  have d02 (x : Candidate G 0 a u) (y : Candidate G 2 a u) := (third G y).1 (first G x).1
  have d12 (x : Candidate G 1 a u) (y : Candidate G 2 a u) := (third G y).2 (second G x).1
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (d01 hi hj)
    | exact False.elim (d01 hj hi)
    | exact False.elim (d02 hi hj)
    | exact False.elim (d02 hj hi)
    | exact False.elim (d12 hi hj)
    | exact False.elim (d12 hj hi)

theorem claim4_1 (P : Law (Ω G)) : overlapAtMost 1 (extension G P) := by
  rintro ⟨a,u⟩
  apply card_le_one.mpr
  exact fun i hi j hj=>candidate_unique G i j a u
    (extension_candidate G P i a u (mem_filter.mp hi).2)
    (extension_candidate G P j a u (mem_filter.mp hj).2)

end
end ColorfulKK.Triangle
