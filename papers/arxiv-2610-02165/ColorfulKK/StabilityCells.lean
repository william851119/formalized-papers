import ColorfulKK.FiberMixtures

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

abbrev Mark (r : ℕ) := Option (Fin r)×Option (Fin r)
abbrev Refined (V : Type*) (r : ℕ) := (V×V)×Mark r

def marker (i : Fin 3) (a : Ω G) (v : V) : Mark r :=
  ![(none,none),(freshOne G (a,v),none),freshTwo G (a,v)] i

def decode (i : Fin 3) (a : Ω G) (c : Mark r) : Refined V r :=
  ![look G 0 a,(rest G 1 a,(G.edgeColor 0 1 a,c.1)),((rest G 2 a).swap,(c.2,c.1))] i

def coarse (i : Fin 3) (k : Refined V r) : Refined V r :=
  ![k,(k.1,(k.2.1,none)),(k.1.swap,(none,none))] i

omit [DecidableEq V] in
theorem coarse_focus (i : Fin 3) (b : Ω G) : look G i (focus G i b)=coarse i (look G 0 b) := by
  fin_cases i <;> simp [coarse,focus,look,rest,labels,Graph.pair,Graph.edgeColor,Graph.vertex,
    Ordered.reindex_tuple,Equiv.swap_apply_def,G.symm (Ordered.tuple b 1) (Ordered.tuple b 0)]

omit [DecidableEq V] in
theorem decode_hit (i : Fin 3) (a b : Ω G) (h : look G i a=coarse i (look G 0 b)) :
    decode G i a (marker G i a (G.vertex 0 b))=look G 0 b := by
  fin_cases i
  · exact h
  · change ((G.vertex 0 a,G.vertex 2 a),(G.edgeColor 0 1 a,G.color (G.vertex 2 a) (G.vertex 0 b)))=_
    change ((G.vertex 0 a,G.vertex 2 a),(G.edgeColor 0 1 a,none))=
      ((G.vertex 1 b,G.vertex 2 b),(G.edgeColor 0 1 b,none)) at h
    have v := congrArg Prod.fst h
    have c := congrArg (fun z : Refined V r=>z.2.1) h
    change _=((G.vertex 1 b,G.vertex 2 b),(G.edgeColor 0 1 b,G.edgeColor 0 2 b))
    dsimp only at v c
    rw [v,c,show G.vertex 2 a=G.vertex 2 b from congrArg Prod.snd v,G.symm]; rfl
  · change ((G.vertex 1 a,G.vertex 0 a),(G.color (G.vertex 1 a) (G.vertex 0 b),G.color (G.vertex 0 a) (G.vertex 0 b)))=_
    have v := congrArg Prod.fst h
    change (G.vertex 0 a,G.vertex 1 a)=(G.vertex 2 b,G.vertex 1 b) at v
    rw [show G.vertex 0 a=G.vertex 2 b from congrArg Prod.fst v,
      show G.vertex 1 a=G.vertex 1 b from congrArg Prod.snd v,G.symm (G.vertex 1 b),G.symm (G.vertex 2 b)]
    rfl

def cellRow (i : Fin 3) (a : Ω G) (c : Mark r) :=
  rowLaw P (look G 0) (G.vertex 0) (decode G i a c)

def marked (i : Fin 3) := push (extension G P i) (fun z=>(z.1,marker G i z.1 z.2))
def cellPair (i : Fin 3) (ac : Ω G×Mark r) := pairedRow (rowLaw P (look G 0) (G.vertex 0)) (ac.1,decode G i ac.1 ac.2)

theorem companion_cells (sym : G.Symmetric P) (i : Fin 3) :
    companionPart G P i=mixture (marked G P i) (cellPair G P i) := by
  let u := look G 0
  let v := G.vertex (d:=3) 0
  let K (t : Refined V r) := rowLaw P (look G i) id (coarse i t)
  let key (a : Ω G) (y : V) := decode G i a (marker G i a y)
  have eqK : reverseOld G P i=K ∘ u := funext (fun b=>congrArg (rowLaw P (look G i) id) (coarse_focus G i b))
  have good (b : Ω G) (pb : 0<P.mass b) (a : Ω G) (pa : 0<(K (u b)).mass a) : key a (v b)=u b := by
    have mass := push_mass_pos_of P (focus G i) pb
    change 0<(push P (Ordered.reindex (Equiv.swap 0 i))).mass (focus G i b) at mass
    rw [sym] at mass
    have pp := push_mass_pos_of P (look G i) mass
    rw [coarse_focus] at pp
    have pos := (mul_pos pp pa)
    change 0<(push P (look G i)).mass (coarse i (u b))*(rowLaw P (look G i) id (coarse i (u b))).mass a at pos
    rw [rowLaw,dif_pos pp] at pos
    simp only at pos
    have numer := (div_pos_iff_of_pos_right pp).mp ((mul_pos_iff_of_pos_left pp).mp pos)
    obtain ⟨x,e,_⟩ := (push_mass_pos_iff ..).mp numer
    have xa : x=a := congrArg Prod.snd e
    subst x
    exact decode_hit G i a b (congrArg Prod.fst e)
  have h := fiber_pair_mixture P u v K key good
  change appendOld (resample P u v) (reverseOld G P i) v=_
  rw [eqK,h]
  let D (z : Ω G×V) := (z.1,key z.1 z.2)
  have mk : push (joint P (K ∘ u)) (fun z=>(z.2,key z.2 (v z.1)))=push (extension G P i) D := by
    rw [←reverse_pair G P sym i,eqK,push_comp]; rfl
  rw [mk]
  apply law_ext_mean; intro f
  rw [mean_mixture,mean_push,mean_mixture,marked,mean_push]; rfl

end
end ColorfulKK.Triangle
