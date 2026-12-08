import ColorfulKK.ThreePairs

namespace ColorfulKK.ThreeColors
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V 3)

def marks (a : Ω G) (v : V) (i : Fin 3) := G.color v (G.vertex i a)

theorem second_fits (P : Law (Ω G)) (i : Fin 3) (a : Ω G) (v w : V)
    (h : 0<(secondLaw G P i).mass ((a,v),w)) :
    Fits (base G a) (marks G a v) (marks G a w) (G.color v w) i ∧ (G.color v w).isSome=true := by
  have old := push_mass_pos_of (secondLaw G P i) Prod.fst h
  rw [(second_spec G P i).1] at old
  obtain ⟨_,x,_,lookEq,hv⟩ := (resample_pos_iff P (look G i) (G.vertex i) a v).mp old
  have colors := first_colors G i a x lookEq
  rw [hv] at colors
  have full := push_mass_pos_of (secondLaw G P i) (fun z=>(seen G i z.1,z.2)) h
  rw [(second_spec G P i).2.1] at full
  obtain ⟨y,ey,_⟩ := (push_mass_pos_iff ..).mp full
  have eqP : G.vertex (prev i) y=G.vertex (prev i) a := congrArg Prod.fst (congrArg Prod.fst ey)
  have eqV : G.vertex i y=v := congrArg Prod.snd (congrArg Prod.fst ey)
  have eqW : G.vertex (next i) y=w := congrArg Prod.snd ey
  refine ⟨⟨colors.1,colors.2,?_,?_,?_⟩,?_⟩
  · change G.color v (G.vertex (prev i) a)≠G.color w (G.vertex (prev i) a)
    rw [←eqV,←eqW,←eqP,G.symm (G.vertex i y),G.symm (G.vertex (next i) y)]
    exact G.proper_at y (prev_ne_self i) (prev_ne_next i) (next_ne_self i).symm
  · change G.color v (G.vertex (prev i) a)≠G.color v w
    rw [←eqV,←eqW,←eqP]
    exact G.proper_at y (prev_ne_self i).symm (next_ne_self i).symm (prev_ne_next i)
  · change G.color w (G.vertex (prev i) a)≠G.color v w
    rw [←eqV,←eqW,←eqP,G.symm (G.vertex i y) (G.vertex (next i) y)]
    exact G.proper_at y (prev_ne_next i).symm (next_ne_self i) (prev_ne_self i)
  · rw [←eqV,←eqW]
    exact G.colored y (next_ne_self i).symm

theorem output_fits (P : Law (Ω G)) (s : Fin 3×Bool) (a : Ω G) (v w : V)
    (h : 0<(output G P s).mass (a,v,w)) :
    DirectedFit (base G a) (marks G a v) (marks G a w) (G.color v w) s ∧ (G.color v w).isSome=true := by
  obtain ⟨⟨⟨b,y⟩,z⟩,arr,p⟩ := (push_mass_pos_iff ..).mp h
  obtain ⟨i,s⟩ := s
  have fit := second_fits G P i b y z p
  cases s
  · obtain ⟨rfl,rfl,rfl⟩ := (show b=a ∧ y=v ∧ z=w by simpa [arrange] using arr)
    exact fit
  · obtain ⟨rfl,rfl,rfl⟩ := (show b=a ∧ z=v ∧ y=w by simpa [arrange] using arr)
    rw [G.symm z y]
    exact fit

theorem claim3_2 (P : Law (Ω G)) : overlapAtMost 1 (output G P) := by
  rintro ⟨a,v,w⟩
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨f,present⟩ := output_fits G P i a v w (mem_filter.mp hi).2
  exact claim3_2_decode _ _ _ _ (base_present G a) (base_injective G a) present f
    (output_fits G P j a v w (mem_filter.mp hj).2).1

/-- With the original triangle fixed, the unordered pair determines the index
and both resampled vertices in their original order (Remark 3.3). -/
theorem remark3_3 (P : Law (Ω G)) {i j : Fin 3} {v w v' w' : V} (a : Ω G)
    (h : 0<(secondLaw G P i).mass ((a,v),w)) (h' : 0<(secondLaw G P j).mass ((a,v'),w'))
    (same : ({v,w} : Finset V)={v',w'}) : i=j ∧ v=v' ∧ w=w' := by
  have f := second_fits G P i a v w h
  have f' := second_fits G P j a v' w' h'
  have cases' : (v=v' ∧ w=w') ∨ (v=w' ∧ w=v') := by
    have h1 := same ▸ (mem_insert_self v {w})
    have h2 := same ▸ (show w∈({v,w}:Finset V) by simp)
    have h3 := same.symm ▸ (mem_insert_self v' {w'})
    have h4 := same.symm ▸ (show w'∈({v',w'}:Finset V) by simp)
    simp only [mem_insert,mem_singleton] at h1 h2 h3 h4
    grind
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have e : (i,false)=(j,false) := claim3_2_decode _ _ _ _ (base_present G a) (base_injective G a) f.2 f.1 f'.1
    exact ⟨congrArg Prod.fst e,rfl,rfl⟩
  · rw [G.symm w v] at f'
    have e : (i,false)=(j,true) := claim3_2_decode _ _ _ _ (base_present G a) (base_injective G a) f.2 f.1 f'.1
    exact False.elim (by simpa using congrArg Prod.snd e)

end
end ColorfulKK.ThreeColors
