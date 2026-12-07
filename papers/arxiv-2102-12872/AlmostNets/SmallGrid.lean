import AlmostNets.Basic

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

abbrev DepthsAt (d n : ℕ) := {a : Fin d → Fin (n+1) // ∑ j,(a j).val=n}
abbrev BoxesAt (q d n : ℕ) := (a : DepthsAt d n) × ((j : Fin d) → Fin (q^(a.val j).val))
abbrev Grid (q d n : ℕ) := Fin d → Fin (q^n)

def BoxesAt.box {q d n} (z : BoxesAt q d n) : BasicBox q d := ⟨fun j ↦ (z.1.val j).val,z.2⟩

theorem depth_le_level {q d} (B : BasicBox q d) (j : Fin d) : B.depth j≤B.level :=
  single_le_sum (f:=B.depth) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)

def indexOfBox {q d n} (B : BasicBox q d) (level : B.level=n) : BoxesAt q d n :=
  ⟨⟨fun j ↦ ⟨B.depth j,Nat.lt_succ_of_le ((depth_le_level B j).trans level.le)⟩,level⟩,B.address⟩

theorem boxesAt_card_le (q d n : ℕ) : Fintype.card (BoxesAt q d n)≤(n+1)^d*q^n := by
  have c (a : DepthsAt d n) : Fintype.card ((j : Fin d) → Fin (q^(a.val j).val))=q^n := by
    simp only [Fintype.card_pi,Fintype.card_fin,prod_pow_eq_pow_sum,a.property]
  rw [Fintype.card_sigma]
  simp only [c,sum_const,card_univ,smul_eq_mul]
  apply Nat.mul_le_mul_right
  exact (Fintype.card_subtype_le _).trans (by simp)

theorem small_test_count {q d n t : ℕ} (hq : 2≤q) (ht : 0<t) (dim : d≤q^t) (small : n<2*(d*t)) :
    Fintype.card (BoxesAt q d n) ≤ q^(8*(d*t)) := by
  have two : 2≤q^t := hq.trans (le_self_pow₀ (by omega) ht.ne')
  have tp : t≤q^t := (Nat.le_of_lt (Nat.lt_two_pow_self : t<2^t)).trans (Nat.pow_le_pow_left hq _)
  have num : n+1≤q^(3*t) := calc
    n+1 ≤ 2*d*t := by rwa [Nat.mul_assoc]
    _ ≤ q^t*q^t*q^t := Nat.mul_le_mul (Nat.mul_le_mul two dim) tp
    _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega
  apply (boxesAt_card_le q d n).trans
  calc
    (n+1)^d*q^n ≤ (q^(3*t))^d*q^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left num d)
    _ = q^(3*t*d+n) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := by apply Nat.pow_le_pow_right (by omega); nlinarith

def gridPoint {q d n} (x : Grid q d n) : Point d := fun j ↦ ((x j).val:ℝ)/(q:ℝ)^n

theorem gridPoint_cube {q d n} (hq : 2≤q) (x : Grid q d n) : HalfOpenCube (gridPoint x) := by
  intro j
  change 0≤((x j).val:ℝ)/(q:ℝ)^n ∧ ((x j).val:ℝ)/(q:ℝ)^n<1
  have qp : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast (x j).isLt)⟩

def gridEvent {q d n} (B : BasicBox q d) : Finset (Grid q d n) := univ.filter (fun z ↦ gridPoint z∈B.carrier)

private theorem grid_coord {q n k : ℕ} (hq : 2≤q) (hk : k≤n) (a : Fin (q^k)) (x : Fin (q^n)) :
    ((x.val:ℝ)/(q:ℝ)^n ∈ Set.Ico ((a.val:ℝ)/(q:ℝ)^k) ((a.val+1:ℝ)/(q:ℝ)^k)) ↔
    a.val*q^(n-k)≤x.val ∧ x.val<(a.val+1)*q^(n-k) := by
  have qp : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have eq : (q:ℝ)^n=(q:ℝ)^(n-k)*(q:ℝ)^k := by rw [←pow_add,Nat.sub_add_cancel hk]
  change _≤_ ∧ _<_ ↔ _
  rw [div_le_div_iff₀ (pow_pos qp _) (pow_pos qp _),div_lt_div_iff₀ (pow_pos qp _) (pow_pos qp _),eq]
  rw [←mul_assoc,←mul_assoc,mul_le_mul_iff_left₀ (pow_pos qp k),mul_lt_mul_iff_left₀ (pow_pos qp k)]
  norm_cast

private def gridEquiv {q d n} (hq : 2≤q) (B : BasicBox q d) (level : B.level=n) :
    ↥(gridEvent (n:=n) B) ≃ ((j : Fin d) → Fin (q^(n-B.depth j))) := by
  let w j := q^(n-B.depth j)
  have dep j := (depth_le_level B j).trans level.le
  have mulw j : q^(B.depth j)*w j=q^n := by rw [←pow_add,Nat.add_sub_of_le (dep j)]
  have bound (z : ↥(gridEvent (n:=n) B)) j : (B.address j).val*w j≤(z.val j).val ∧
      (z.val j).val<((B.address j).val+1)*w j := (grid_coord hq (dep j) _ _).mp ((mem_filter.mp z.property).2 j)
  let make (c : (j : Fin d) → Fin (q^(n-B.depth j))) (j : Fin d) : Fin (q^n) :=
    ⟨(B.address j).val*w j+(c j).val,(Nat.add_lt_add_left (c j).isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ (B.address j).isLt).trans_eq (mulw j))⟩
  refine ⟨fun z j ↦ ⟨(z.val j).val-(B.address j).val*w j,?_⟩,
    fun c ↦ ⟨make c,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_,?_⟩
  · have h := (bound z j).2
    have lower := (bound z j).1
    rw [Nat.succ_mul] at h
    dsimp [w] at *
    omega
  · intro j
    apply (grid_coord hq (dep j) _ _).mpr
    dsimp only [make]
    rw [Nat.succ_mul]
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (c j).isLt _⟩
  · intro z; apply Subtype.ext; funext j; apply Fin.ext
    exact Nat.add_sub_of_le (bound z j).1
  · intro c; funext j; apply Fin.ext; simp [make]

theorem grid_event_count {q d n} (hq : 2≤q) (B : BasicBox q d) (level : B.level=n) :
    (gridEvent (n:=n) B).card*q^n=Fintype.card (Grid q d n) := by
  have count := Fintype.card_congr (gridEquiv hq B level)
  simp only [Fintype.card_coe,Fintype.card_pi,Fintype.card_fin,prod_pow_eq_pow_sum] at count
  have e : (∑ j : Fin d,(n-B.depth j))+n=d*n := by
    conv_lhs => rhs; rw [← level]
    change _+(∑ j,B.depth j)=_
    rw [←sum_add_distrib]
    have term (j : Fin d) : n-B.depth j+B.depth j=n := Nat.sub_add_cancel ((depth_le_level B j).trans level.le)
    simp [term]
  rw [count,←pow_add,e]
  simp [Grid,← pow_mul,Nat.mul_comm]

end
end AlmostNets
