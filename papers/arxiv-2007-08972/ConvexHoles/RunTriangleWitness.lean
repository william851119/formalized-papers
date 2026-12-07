import ConvexHoles.RunRealization

namespace ConvexHoles.DoubleRun
open Finset
open scoped Classical
noncomputable section

private theorem triangle_signs {a b c x : Space 2}
    (abc : planarOrientation a b c≠0) (abx : planarOrientation a b x≠0)
    (bcx : planarOrientation b c x≠0) (cax : planarOrientation c a x≠0)
    (hx : x∈convexHull ℝ ({a,b,c}:Set _)) :
    posSign (planarOrientation a b c)=posSign (planarOrientation a b x) ∧
    posSign (planarOrientation a b c)=posSign (planarOrientation b c x) ∧
    posSign (planarOrientation a b c)=posSign (planarOrientation c a x) := by
  rcases lt_or_gt_of_ne abc with neg|pos
  · have rev : 0<planarOrientation a c b := by rw [orientation_swap]; linarith
    have cyc : ({a,c,b}:Set (Space 2))={a,b,c} := by ext z; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    obtain ⟨ca,bc,ab⟩ := (mem_triangle_iff_sides rev).mp (cyc ▸ hx)
    have flip (p q z : Space 2) : planarOrientation p q z= -planarOrientation q p z := by unfold planarOrientation; ring
    rw [flip] at ca bc ab
    have h₁ : ¬0<planarOrientation a b x := by linarith
    have h₂ : ¬0<planarOrientation b c x := by linarith
    have h₃ : ¬0<planarOrientation c a x := by linarith
    simp [posSign,neg.not_gt,h₁,h₂,h₃]
  · obtain ⟨h₁,h₂,h₃⟩ := (mem_triangle_iff_sides pos).mp hx
    simp [posSign,pos,h₁.lt_of_ne abx.symm,h₂.lt_of_ne bcx.symm,h₃.lt_of_ne cax.symm]

theorem triangle_true_of_hull {n : ℕ} {p : ℕ→Space 2} {V : Finset (Space 2)} (gp : GeneralPosition V)
    (inside : ∀i<n,p i∈V) (ordered : Set.InjOn (fun i=>p i 0) (Set.Iio n))
    {x a b c : ℕ} (xn : x<n) (an : a<n) (bn : b<n) (cn : c<n)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ax : a≠x) (bx : b≠x) (cx : c≠x)
    (hx : p x∈convexHull ℝ ({p a,p b,p c}:Set _)) : triangle (rawTurn n p) x a b c=true := by
  have same {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) :
      area n p i j k=planarOrientation (p i) (p j) (p k) := by simp [area,homogeneous,hi.ne,hj.ne,hk.ne,det_affine]
  have non {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      planarOrientation (p i) (p j) (p k)≠0 := by rw [←same hi hj hk]; exact area_ne gp inside ordered hi.le hj.le hk.le ij ik jk
  obtain ⟨e₁,e₂,e₃⟩ := triangle_signs (non an bn cn ab ac bc) (non an bn xn ab ax bx)
    (non bn cn xn bc bx cx) (non cn an xn ac.symm cx ax) hx
  simp only [triangle,sorted_turn_real gp inside ordered an.le bn.le cn.le ab ac bc,
    sorted_turn_real gp inside ordered an.le bn.le xn.le ab ax bx,
    sorted_turn_real gp inside ordered bn.le cn.le xn.le bc bx cx,
    sorted_turn_real gp inside ordered cn.le an.le xn.le ac.symm cx ax,
    rawTurn,same an bn cn,same an bn xn,same bn cn xn,same cn an xn,←e₁,←e₂,←e₃,beq_self_eq_true,Bool.and_self]

private theorem sorted_three {a b c : ℕ} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃i j k : ℕ,i<j ∧ j<k ∧ ({i,j,k}:Finset ℕ)={a,b,c} := by
  rcases lt_or_gt_of_ne ab with h|h <;> rcases lt_or_gt_of_ne ac with u|u <;> rcases lt_or_gt_of_ne bc with v|v <;>
    first | omega | exact ⟨a,b,c,by omega,by omega,by grind⟩ | exact ⟨a,c,b,by omega,by omega,by grind⟩ |
      exact ⟨b,a,c,by omega,by omega,by grind⟩ | exact ⟨b,c,a,by omega,by omega,by grind⟩ |
      exact ⟨c,a,b,by omega,by omega,by grind⟩ | exact ⟨c,b,a,by omega,by omega,by grind⟩

/-- A triangular witness with its vertices in increasing index order. -/
theorem witness_of_hull {n : ℕ} {p : ℕ→Space 2} {V : Finset (Space 2)} (gp : GeneralPosition V)
    (inside : ∀i<n,p i∈V) (ordered : Set.InjOn (fun i=>p i 0) (Set.Iio n))
    {H : Finset ℕ} (bounded : H⊆range n) (room : 3≤H.card) {x : ℕ} (xn : x<n) (outside : x∉H)
    (hx : p x∈convexHull ℝ (H.image p:Set _)) :
    ∃a∈H,∃b∈H,∃c∈H,a<b ∧ b<c ∧ triangle (rawTurn n p) x a b c=true := by
  have inj {i j : ℕ} (hi : i<n) (hj : j<n) (eq : p i=p j) : i=j := ordered hi hj (congrArg (fun z : Space 2=>z 0) eq)
  have inN {i} (ih : i∈H) : i<n := mem_range.mp (bounded ih)
  have notMem : p x∉H.image p := by
    rintro h
    obtain ⟨i,ih,eq⟩ := mem_image.mp h
    exact outside (inj (inN ih) xn eq ▸ ih)
  let K := insert (p x) (H.image p)
  have kV : K⊆V := insert_subset (inside x xn) (by intro y ym; obtain ⟨i,ih,rfl⟩ := mem_image.mp ym; exact inside i (inN ih))
  have sz : 4≤K.card := by simpa [K,card_insert_of_notMem notMem,card_image_of_injOn (fun i hi j hj=>inj (inN hi) (inN hj))] using Nat.add_le_add_right room 1
  have erase : K.erase (p x)=H.image p := erase_insert notMem
  obtain ⟨y,ym,z,zm,w,wm,yz,yw,zw,cert⟩ := triangle_at_inner_point (generalPosition_subset gp kV) sz (mem_insert_self ..) (erase ▸ hx)
  rw [erase] at ym zm wm
  obtain ⟨i,ih,rfl⟩ := mem_image.mp ym
  obtain ⟨j,jh,rfl⟩ := mem_image.mp zm
  obtain ⟨k,kh,rfl⟩ := mem_image.mp wm
  obtain ⟨a,b,c,ab,bc,eq⟩ := sorted_three (fun e=>yz (congrArg p e)) (fun e=>yw (congrArg p e)) (fun e=>zw (congrArg p e))
  have sub : ({a,b,c}:Finset ℕ)⊆H := eq ▸ insert_subset ih (insert_subset jh (singleton_subset_iff.mpr kh))
  have ah := sub (mem_insert_self ..)
  have bh : b∈H := sub (by simp)
  have ch : c∈H := sub (by simp)
  have rearrange : ({p a,p b,p c}:Set (Space 2))= {p i,p j,p k} := by
    simpa using congrArg (fun S : Finset ℕ => (↑(S.image p) : Set (Space 2))) eq
  obtain ⟨t,h₁,h₂,h₃⟩ := cert
  simp only [tripleSign,decide_eq_true_eq] at t h₁ h₂ h₃
  exact ⟨a,ah,b,bh,c,ch,ab,bc,triangle_true_of_hull gp inside ordered xn (inN ah) (inN bh) (inN ch) ab.ne (ab.trans bc).ne bc.ne
    (fun eq=>outside (eq ▸ ah)) (fun eq=>outside (eq ▸ bh)) (fun eq=>outside (eq ▸ ch))
    (rearrange ▸ (mem_triangle_iff_sides t).mpr ⟨h₁.le,h₂.le,h₃.le⟩)⟩

end
end ConvexHoles.DoubleRun
