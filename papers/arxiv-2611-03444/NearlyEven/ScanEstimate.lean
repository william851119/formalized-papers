import NearlyEven.SurvivorBound
import NearlyEven.ScanScale

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy Filter
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem scan_union (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1)
    (W A : Finset V) {q : ℝ} (hq : q≤1) (rates : RandomPart θ A q)
    (before : ∀x∈W,∀y∈A,x<y) (t : ℕ) :
    prob (bitPi θ lo hi) (fun u=>remaining (W∪A) (tapeLabels u)∉family A t)≤
      (W.card:ℝ)*(W∪A).card*(1-q)^A.card+(A.card:ℝ)^(2*t+2)*(1-q)^((t+1)^2) := by
  let S := W∪A
  let D := bitPi θ lo hi
  let R (u : Tape V) := remaining S (tapeLabels u)
  let Q := A.powersetCard (t+1)
  let E : ↥W ⊕ (↥Q×↥Q) → Tape V→Prop
    | .inl x=>fun u=>x.val∈R u
    | .inr (x,y)=>fun u=>(∀a∈x.val,∀b∈y.val,a<b) ∧ x.val⊆R u ∧ Disjoint y.val (R u)
  have cover (u : Tape V) (bad : R u∉family A t) : ∃i,E i u := by
    by_cases sub : R u⊆A
    · obtain ⟨x,mx,y,my,inside,off,o⟩ := ordered_obstruction sub bad
      exact ⟨.inr (⟨x,mx⟩,⟨y,my⟩),o,inside,off⟩
    · obtain ⟨x,hx,xa⟩ := not_subset.mp sub
      have xw := (mem_union.mp (mem_sdiff.mp hx).1).resolve_right xa
      exact ⟨.inl ⟨x,xw⟩,hx⟩
  refine ((prob_mono D _ _ cover).trans (prob_union_le D E)).trans ?_
  rw [Fintype.sum_sum_type]
  have left (x : ↥W) := claim2_6 θ lo hi hq S A rates subset_union_right x.val (before x.val x.prop)
  have right (xy : ↥Q×↥Q) : prob D (E (.inr xy))≤(1-q)^((t+1)^2) := by
    let x := xy.1.val
    let y := xy.2.val
    obtain ⟨sx,cx⟩ := mem_powersetCard.mp xy.1.prop
    obtain ⟨sy,cy⟩ := mem_powersetCard.mp xy.2.prop
    by_cases order : ∀a∈x,∀b∈y,a<b
    · exact (prob_mono D _ _ (fun u h=>h.2 : ∀u,E (.inr xy) u→x⊆R u ∧ Disjoint y (R u))).trans
        (by simpa [x,y,cx,cy,pow_two] using claim2_7 θ lo hi S A x y hq rates sy (sy.trans subset_union_right) order)
    · exact empty_bound D _ (fun ⟨_,a⟩=>order a.1) (pow_nonneg (sub_nonneg.mpr hq) _)
  refine (add_le_add (sum_le_sum (fun x _=>left x)) (sum_le_sum (fun xy _=>right xy))).trans ?_
  simp only [sum_const,card_univ,Fintype.card_coe,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  rw [←mul_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hq) _)
  have cap : (Q.card:ℝ)≤(A.card:ℝ)^(t+1) := by
    dsimp [Q]; rw [card_powersetCard]; exact_mod_cast Nat.choose_le_pow A.card (t+1)
  calc
    _ ≤ (A.card:ℝ)^(t+1)*(A.card:ℝ)^(t+1) := mul_self_le_mul_self (by positivity) cap
    _ = _ := by rw [←pow_add]; congr 1; omega

/-- Source Lemma 2.5. The size threshold depends only on q. -/
theorem lemma2_5 {q : ℝ} (hq : 0<q) (h1 : q<1) :
    ∀ᶠ s : ℕ in atTop, ∀{V : Type*} [Fintype V] [LinearOrder V]
      (W A : Finset V) (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1)
      (_rates : RandomPart θ A q), A.card=s→(∀x∈W,∀y∈A,x<y)→
      prob (bitPi θ lo hi) (fun u=>remaining (W∪A) (tapeLabels u)∉family A ⌈Real.sqrt (s:ℝ)⌉₊)≤
      ((W∪A).card:ℝ)^2*(1-q)^((s:ℝ)/2) := by
  filter_upwards [eventual_choices hq h1,eventually_ge_atTop 1] with s scale pos
  intro V _ _ W A θ lo hi rates card before
  let S := W∪A
  let t := ⌈Real.sqrt (s:ℝ)⌉₊
  let c := 1-q
  have cp : 0<c := sub_pos.mpr h1
  have co : c≤1 := by dsimp [c]; linarith
  have ts : s≤(t+1)^2 := by
    have h := Nat.le_ceil (Real.sqrt (s:ℝ))
    have p := Real.sq_sqrt (Nat.cast_nonneg s)
    have r := Real.sqrt_nonneg (s:ℝ)
    change Real.sqrt (s:ℝ)≤(t:ℝ) at h
    exact_mod_cast (show (s:ℝ)≤((t:ℝ)+1)^2 by nlinarith)
  have small : c^((t+1)^2)≤c^s := pow_le_pow_of_le_one cp.le co ts
  have expBound : c^s≤c^((s:ℝ)/2) := by
    rw [←Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_ge cp co; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have pairBound : (s:ℝ)^(2*t+2)*c^((t+1)^2)≤c^((s:ℝ)/2) := by
    calc
      _ ≤ c^(-(s:ℝ)/2)*c^s := mul_le_mul scale small (pow_nonneg cp.le _) (Real.rpow_nonneg cp.le _)
      _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_add cp]; congr 1; ring
  have dis : Disjoint W A := disjoint_left.mpr (fun x hx ha=>lt_irrefl _ (before x hx x ha))
  have size : S.card=W.card+s := by simp only [S,card_union_of_disjoint dis,card]
  have weight : (W.card:ℝ)*S.card+1≤(S.card:ℝ)^2 := by
    have nn : (1:ℝ)≤S.card := by exact_mod_cast (show 1≤S.card by omega)
    have gap : (W.card:ℝ)+1≤S.card := by exact_mod_cast (show W.card+1≤S.card by omega)
    nlinarith only [nn,mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α:=ℝ) S.card)]
  have union := scan_union θ lo hi W A h1.le rates before t
  rw [card] at union
  refine union.trans ?_
  calc
    _ ≤ (W.card:ℝ)*S.card*c^((s:ℝ)/2)+c^((s:ℝ)/2) :=
      add_le_add (mul_le_mul_of_nonneg_left expBound (by positivity)) pairBound
    _ = ((W.card:ℝ)*S.card+1)*c^((s:ℝ)/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right weight (Real.rpow_nonneg cp.le _)

end
end NearlyEven.Scan
