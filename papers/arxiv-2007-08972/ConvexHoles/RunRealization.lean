import ConvexHoles.RunBrackets

namespace ConvexHoles.DoubleRun
open Finset
open scoped Classical
noncomputable section

def homogeneous (n : ℕ) (p : ℕ→Space 2) (i : ℕ) : Fin 3→ℝ :=
  if i=n then vertical else affinePoint (p i)

def area (n : ℕ) (p : ℕ→Space 2) (a b c : ℕ) : ℝ := det (homogeneous n p a) (homogeneous n p b) (homogeneous n p c)

theorem area_ne {n : ℕ} {p : ℕ→Space 2} {V : Finset (Space 2)} (gp : GeneralPosition V)
    (inside : ∀i<n,p i∈V) (ordered : Set.InjOn (fun i=>p i 0) (Set.Iio n))
    {a b c : ℕ} (an : a≤n) (bn : b≤n) (cn : c≤n) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    area n p a b c≠0 := by
  have dx {i j : ℕ} (hi : i<n) (hj : j<n) (ne : i≠j) : p i 0≠p j 0 := fun eq=>ne (ordered hi hj eq)
  have diff {i j : ℕ} (hi : i<n) (hj : j<n) (ne : i≠j) : p i≠p j := fun eq => dx hi hj ne (congrArg (fun x : Space 2=>x 0) eq)
  unfold area
  by_cases ha : a=n
  · subst a
    simpa [homogeneous,bc,ab.symm,ac.symm,det_vertical] using sub_ne_zero.mpr (dx (cn.lt_of_ne ac.symm) (bn.lt_of_ne ab.symm) bc.symm)
  by_cases hb : b=n
  · subst b
    rw [det_cyclic]
    simpa [homogeneous,ha,bc.symm,det_vertical] using sub_ne_zero.mpr (dx (an.lt_of_ne ha) (cn.lt_of_ne bc.symm) ac)
  by_cases hc : c=n
  · subst c
    rw [←det_cyclic (homogeneous n p n)]
    simpa [homogeneous,ha,hb,det_vertical] using sub_ne_zero.mpr (dx (bn.lt_of_ne hb) (an.lt_of_ne ha) ab.symm)
  have al := an.lt_of_ne ha
  have bl := bn.lt_of_ne hb
  have cl := cn.lt_of_ne hc
  simpa only [homogeneous,if_neg ha,if_neg hb,if_neg hc,det_affine] using
    orientation_nonzero gp (inside a al) (inside b bl) (inside c cl) (diff al bl ab) (diff al cl ac) (diff bl cl bc)

def rawTurn (n : ℕ) (p : ℕ→Space 2) (a b c : ℕ) : Bool := posSign (area n p a b c)

theorem sorted_turn_real {n : ℕ} {p : ℕ→Space 2} {V : Finset (Space 2)} (gp : GeneralPosition V)
    (inside : ∀i<n,p i∈V) (ordered : Set.InjOn (fun i=>p i 0) (Set.Iio n))
    {a b c : ℕ} (an : a≤n) (bn : b≤n) (cn : c≤n) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    sortedTurn (rawTurn n p) a b c=rawTurn n p a b c := by
  have cycle (x y z : ℕ) : rawTurn n p x y z=rawTurn n p y z x :=
    congrArg posSign (det_cyclic ..)
  have swap {x y z : ℕ} (nz : area n p x y z≠0) : rawTurn n p x z y= !(rawTurn n p x y z) := by
    change posSign (det _ _ _)=_
    rw [det_swap]
    exact sign_neg nz
  obtain lt|gt := lt_or_gt_of_ne ab
  · rw [sortedTurn,if_pos lt]
    by_cases hi : b<c
    · simp [hi]
    rw [if_neg hi]
    by_cases low : a<c
    · rw [if_pos low,swap (area_ne gp inside ordered an bn cn ab ac bc),Bool.not_not]
    · rw [if_neg low,cycle c a b]
  · rw [sortedTurn,if_neg gt.not_gt]
    by_cases hi : a<c
    · rw [if_pos hi,cycle b a c,swap (area_ne gp inside ordered an bn cn ab ac bc),Bool.not_not]
    rw [if_neg hi]
    by_cases low : b<c
    · rw [if_pos low,←cycle a b c]
    · rw [if_neg low,cycle c b a,cycle b a c,swap (area_ne gp inside ordered an bn cn ab ac bc),Bool.not_not]

def frameOf {n : ℕ} {p : ℕ→Space 2} {V : Finset (Space 2)} (gp : GeneralPosition V)
    (inside : ∀i<n,p i∈V) (ordered : Set.InjOn (fun i=>p i 0) (Set.Iio n)) : Frame n where
  turn := rawTurn n p
  rank i a b c d nd bounds := by
    simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_true] at nd
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true] at bounds
    dsimp only
    rw [sorted_turn_real gp inside ordered (a:=i) (b:=a) (c:=b) (by omega) (by omega) (by omega) (by tauto) (by tauto) (by tauto),
      sorted_turn_real gp inside ordered (a:=i) (b:=c) (c:=d) (by omega) (by omega) (by omega) (by tauto) (by tauto) (by tauto),
      sorted_turn_real gp inside ordered (a:=i) (b:=a) (c:=c) (by omega) (by omega) (by omega) (by tauto) (by tauto) (by tauto),
      sorted_turn_real gp inside ordered (a:=i) (b:=b) (c:=d) (by omega) (by omega) (by omega) (by tauto) (by tauto) (by tauto),
      sorted_turn_real gp inside ordered (a:=i) (b:=a) (c:=d) (by omega) (by omega) (by omega) (by tauto) (by tauto) (by tauto),
      sorted_turn_real gp inside ordered (a:=i) (b:=b) (c:=c) (by omega) (by omega) (by omega) (by tauto) (by tauto) (by tauto)]
    apply det_rank_relation <;> apply area_ne gp inside ordered <;> first | omega | tauto
  affine a b c d ab bc cd dn := by
    have all (i j k : ℕ) (iN : i<n) (jN : j<n) (kN : k<n) :
        area n p i j k=planarOrientation (p i) (p j) (p k) := by simp [area,homogeneous,iN.ne,jN.ne,kN.ne,det_affine]
    unfold rawTurn
    rw [all b c d (by omega) (by omega) (by omega),all a c d (by omega) (by omega) (by omega),
      all a b d (by omega) (by omega) (by omega),all a b c (by omega) (by omega) (by omega)]
    apply det_affine_relation <;> rw [←all _ _ _ (by omega) (by omega) (by omega)] <;>
      apply area_ne gp inside ordered <;> omega

end
end ConvexHoles.DoubleRun
