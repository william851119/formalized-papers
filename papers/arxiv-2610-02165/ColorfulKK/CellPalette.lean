import ColorfulKK.StabilityCells

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {A U V : Type*} [Fintype A] [Fintype U] [Fintype V]

theorem push_joint_row (P : Law A) (K : A→Law U) (m : A→U→V) :
    push (joint P K) (fun z=>(z.1,m z.1 z.2))=joint P (fun a=>push (K a) (m a)) := by
  apply law_ext_mean; intro f
  rw [mean_push,mean_joint,mean_joint]
  apply mean_congr_pos; intro a _
  rw [mean_push]; rfl

theorem uniform_image_law (S : Finset A) (ne : S.Nonempty) (f : A→U) (inj : Function.Injective f) :
    push (uniform S ne) f=uniform (S.image f) (ne.image f) := by
  apply Law.ext_mass; intro u
  rw [push_mass,uniform_mass,card_image_of_injective _ inj]
  by_cases h : u∈S.image f
  · obtain ⟨a,mem,rfl⟩ := mem_image.mp h
    rw [if_pos h,sum_eq_single a]
    · simp [mem]
    · intro b _ ne; simp [(inj.ne ne)]
    · simp
  · rw [if_neg h]
    apply sum_eq_zero; intro a _
    by_cases mem : a∈S
    · simp [show f a≠u from fun eq=>h (eq ▸ mem_image_of_mem f mem)]
    · simp [mem]

namespace Triangle
variable {r : ℕ} [DecidableEq V] (G : Graph V r) (P : Law (Ω G))

def marks (i : Fin 3) (a : Ω G) : Finset (Mark r) :=
  ![{(none,none)},(onePalette G a).image (fun c=>(c,none)),twoPalette G a] i

omit [DecidableEq V] in
theorem marks_card (i : Fin 3) (a : Ω G) : (marks G i a).card=![1,r-2,(r-1)*(r-2)] i := by
  fin_cases i
  · simp [marks]
  · change ((onePalette G a).image _).card=r-2
    rw [card_image_of_injective _ (fun x y eq=>congrArg Prod.fst eq),onePalette_size]
  · exact twoPalette_size ..

omit [DecidableEq V] in
theorem marks_nonempty (hr : 3≤r) (i : Fin 3) (a : Ω G) : (marks G i a).Nonempty := by
  apply card_pos.mp; rw [marks_card]; fin_cases i
  · exact Nat.zero_lt_one
  · change 0<r-2; omega
  · exact Nat.mul_pos (by omega) (by omega)

def idealMark (hr : 3≤r) (i : Fin 3) (a : Ω G) := uniform (marks G i a) (marks_nonempty G hr i a)
def actualMark (i : Fin 3) (a : Ω G) := push (rowLaw P (look G i) (G.vertex i) (look G i a)) (marker G i a)

theorem marked_row (i : Fin 3) : marked G P i=joint P (actualMark G P i) :=
  push_joint_row P (fun a=>rowLaw P (look G i) (G.vertex i) (look G i a)) (marker G i)

theorem palette_close (hr : 3≤r) (sym : G.Symmetric P) (i : Fin 3) :
    tv (marked G P i) (joint P (idealMark G hr i))≤sqrt ((4*((r:ℝ)-2)*((r:ℝ)-1)*slack G P)/2) := by
  fin_cases i
  · have eq : marked G P 0=joint P (idealMark G hr 0) := by
      rw [marked_row]; congr 1; funext a; apply Law.ext_mass; intro c
      simp only [actualMark,push_mass,idealMark,uniform_mass]
      change (∑v,if (none,none)=c then _ else 0)=(if c∈{(none,none)} then _ else 0)
      by_cases h : (none,none)=c
      · subst c; simp [Law.total,marks]
      · simp [h,Ne.symm h]
    change tv (marked G P 0) (joint P (idealMark G hr 0))≤_
    rw [eq,tv_self]; positivity
  · let tag (z : Ω G×Option (Fin r)) := (z.1,(z.2,(none : Option (Fin r))))
    have e := tv_push (push (extension G P 1) (fun z=>(z.1,freshOne G z))) (joint P (paletteLaw G hr)) tag
    rw [push_comp] at e
    have ideal : push (joint P (paletteLaw G hr)) tag=joint P (idealMark G hr 1) := by
      rw [show push (joint P (paletteLaw G hr)) tag=joint P (fun a=>push (paletteLaw G hr a) (fun c=>(c,(none : Option (Fin r))))) from push_joint_row P (paletteLaw G hr) (fun _ c=>(c,(none : Option (Fin r))))]
      congr 1; funext a
      have h := uniform_image_law (onePalette G a) (card_pos.mp (by rw [onePalette_size]; omega))
        (fun c=>(c,(none : Option (Fin r)))) (fun x y eq=>congrArg Prod.fst eq)
      unfold paletteLaw idealMark
      rw [h]
      congr 1
      ext c; simp [marks,Finset.mem_image]
    rw [ideal] at e
    exact e.trans (onePalette_close G P hr sym)
  · exact twoPalette_close G P hr sym

abbrev SplitCell (a : Ω G) := (i : Fin 3) × ↥(marks G i a)

omit [DecidableEq V] in
theorem splitCell_card (hr : 3≤r) (a : Ω G) : Fintype.card (SplitCell G a)=(r-1)^2 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_coe,marks_card,Fin.sum_univ_three]
  change 1+(r-2)+(r-1)*(r-2)=(r-1)^2
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le hr
  subst r
  simp [Nat.add_sub_assoc,Nat.add_comm]; ring

end Triangle
end
end ColorfulKK
