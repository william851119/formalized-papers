import BoxDichotomy.CoverBins

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def firstBin (l p : ℕ) := (l+p-1)/p

def pointNode (e : X ≃ Fin (Fintype.card X)) (p : ℕ) {H : ℕ} (z : Nodes H) :=
  univ.filter fun x=>(e x).val/p/2^z.1.val=z.2.val

def intervalNode (a b : Y→ℕ) (p : ℕ) {H : ℕ} (z : Nodes H) :=
  univ.filter fun y=> canonical H (firstBin (a y) p) (b y/p) z.1.val z.2.val

def boundary (a b : Y→ℕ) (p j : ℕ) :=
  univ.filter fun y=>a y/p=j ∨ b y/p=j

theorem node_complete (e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ) {p H : ℕ} (hp : 0<p)
    (z : Nodes H) {x : X} {y : Y} (hx : x∈pointNode e p z) (hy : y∈intervalNode a b p z) :
    a y≤(e x).val ∧ (e x).val<b y := by
  let i := (e x).val
  let w := 2^z.1.val
  have wn : 0<w := by dsimp [w]; positivity
  have bin : i/p/w=z.2.val := (mem_filter.mp hx).2
  obtain ⟨lb,rb⟩ := (mem_filter.mp hy).2.2.1
  change firstBin (a y) p≤z.2.val*w at lb
  change (z.2.val+1)*w≤b y/p at rb
  have floor : z.2.val*w≤i/p := (Nat.le_div_iff_mul_le wn).mp bin.ge
  have ceil : i/p<(z.2.val+1)*w := (Nat.div_lt_iff_lt_mul wn).mp (by omega)
  have low : a y≤ firstBin (a y) p*p := by
    dsimp [firstBin]
    have h := Nat.lt_mul_div_succ (a y+p-1) hp
    rw [Nat.mul_succ,Nat.mul_comm p] at h
    omega
  have high : b y/p*p≤b y := Nat.div_mul_le_self ..
  refine ⟨low.trans ((Nat.mul_le_mul_right p (lb.trans floor)).trans (Nat.div_mul_le_self i p)),?_⟩
  apply (Nat.div_lt_iff_lt_mul hp).mp (ceil.trans_le rb) |>.trans_le high

theorem node_or_boundary (e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ) {p : ℕ} (hp : 0<p)
    (x : X) (y : Y) (hit : a y≤(e x).val ∧ (e x).val<b y) :
    (∃z : Nodes (height (Fintype.card X) p),x∈pointNode e p z ∧ y∈intervalNode a b p z) ∨
      y∈boundary a b p ((e x).val/p) := by
  let i := (e x).val/p
  let H := height (Fintype.card X) p
  by_cases inRun : firstBin (a y) p≤i ∧ i<b y/p
  · obtain ⟨h,hH,good⟩ := covered inRun.1 inRun.2 H
    have range : i<2^H := (Nat.div_le_div_right (e x).isLt.le).trans_lt (bin_lt ..)
    exact Or.inl ⟨⟨⟨h,by omega⟩,⟨i/2^h,node hH range⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,good⟩⟩
  · right
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    have lower : a y/p≤i := Nat.div_le_div_right hit.1
    have upper : i≤b y/p := Nat.div_le_div_right hit.2.le
    have near : firstBin (a y) p≤a y/p+1 := by
      dsimp [firstBin]
      apply le_trans (Nat.div_le_div_right (Nat.sub_le (a y+p) 1))
      rw [Nat.add_div_right _ hp]
    omega

theorem point_total (e : X ≃ Fin (Fintype.card X)) (p H : ℕ) :
    ∑z : Nodes H,(pointNode e p z).card ≤ (H+1)*Fintype.card X := by
  apply sum_sizes
  intro x
  apply (card_le_card_of_injOn (fun z : Nodes H=>z.1) (t:=univ) (fun _ _=>mem_univ _) ?_).trans_eq (by simp)
  intro i hi j hj eq
  obtain ⟨i,u⟩ := i
  obtain ⟨j,v⟩ := j
  dsimp at eq
  subst j
  congr 1
  apply Fin.ext
  exact (mem_filter.mp (mem_filter.mp hi).2).2.symm.trans (mem_filter.mp (mem_filter.mp hj).2).2

theorem interval_total (a b : Y→ℕ) (p H : ℕ) :
    ∑z : Nodes H,(intervalNode a b p z).card ≤ (2*(H+1))*Fintype.card Y := by
  apply sum_sizes
  intro y
  let allowed (h : Fin (H+1)) : Finset (Fin (2^(H-h.val))) := univ.filter (fun j=>
    canonical H (firstBin (a y) p) (b y/p) h.val j.val)
  have bound (h : Fin (H+1)) : (allowed h).card≤2 := by
    by_cases last : h.val=H
    · apply (card_le_univ _).trans
      simp [last]
    · let S : Finset ℕ := {(firstBin (a y) p+2^h.val-1)/2^h.val, b y/p/2^h.val-1}
      apply (card_le_card_of_injOn Fin.val (t:=S) ?_ Fin.val_injective.injOn).trans (card_le_two ..)
      intro j hj
      obtain ⟨_,ok,cap⟩ := (mem_filter.mp hj).2
      exact (by simpa [S] using one_of_two ok (cap.resolve_left last))
  have eq : (univ.filter (fun z : Nodes H=>y∈intervalNode a b p z)) = univ.sigma allowed := by
    ext ⟨h,j⟩
    simp [intervalNode,allowed]
  rw [eq,card_sigma]
  exact (sum_le_sum (fun h _=>bound h)).trans_eq (by simp [Nat.mul_comm])

theorem boundary_total (a b : Y→ℕ) (p H : ℕ) :
    ∑j : Fin (2^H),(boundary a b p j.val).card≤2*Fintype.card Y := by
  apply sum_sizes
  intro y
  apply (card_le_card_of_injOn Fin.val (t:={a y/p,b y/p}) ?_ Fin.val_injective.injOn).trans (card_le_two ..)
  intro j hj
  have yes := (mem_filter.mp (mem_filter.mp hj).2).2
  simpa [eq_comm] using yes

end
end BoxDichotomy.Cover
