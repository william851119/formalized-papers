import EmptyBoxes.Padding
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith

namespace EmptyBoxes
open Finset
open scoped Classical
noncomputable section

def slabTag {d : ℕ} (hd : 0<d) (k : ℕ) (x : Point d) : ℕ :=
  ⌊(k:ℝ)*x ⟨0,hd⟩⌋₊

def slabExpand {d : ℕ} (hd : 0<d) (k j : ℕ) (x : Point d) (i : Fin d) : ℝ :=
  if i=⟨0,hd⟩ then (k:ℝ)*x i-j else x i

/-- The geometric estimate for any specified slab. -/
theorem expand_slab {d k j : ℕ} (hd : 0<d) (hk : 0<k) (jp : j<k) (P : Finset (Point d))
    (cube : ∀ x∈P,inCube x) :
    let Q := (P.filter (fun x => slabTag hd k x=j)).image (slabExpand hd k j)
    (∀ y∈Q,inCube y) ∧ dispersion Q≤(k:ℝ)*dispersion P := by
  let i₀ : Fin d := ⟨0,hd⟩
  let tag (x : Point d) := ⌊(k:ℝ)*x i₀⌋₊
  have kr : (0:ℝ)<k := by exact_mod_cast hk
  let S := P.filter (fun x => tag x=j)
  let expand (x : Point d) (i : Fin d) : ℝ := if i=i₀ then (k:ℝ)*x i-j else x i
  let squash (x : Point d) (i : Fin d) : ℝ := if i=i₀ then (j+x i)/(k:ℝ) else x i
  let Q := S.image expand
  change (∀ y∈Q,inCube y) ∧ dispersion Q≤(k:ℝ)*dispersion P
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xp,tg⟩ := mem_filter.mp hx
    intro i
    by_cases eq : i=i₀
    · subst i
      have low := Nat.floor_le (mul_nonneg kr.le (cube x xp i₀).1)
      have high := Nat.lt_floor_add_one ((k:ℝ)*x i₀)
      change ⌊(k:ℝ)*x i₀⌋₊=j at tg
      rw [tg] at low high
      simp only [expand,if_pos rfl]
      constructor <;> linarith
    · simpa [expand,eq] using cube x xp i
  · apply dispersion_le (mul_nonneg kr.le (dispersion_nonneg P))
    intro B unit miss
    let A : Box d := ⟨squash B.lo,squash B.hi⟩
    have holds : A.InUnit := by
      intro i
      by_cases eq : i=i₀
      · simp only [A,squash,if_pos eq]
        refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (unit i).1) kr.le,
          (div_lt_div_iff_of_pos_right kr).mpr (by linarith [(unit i).2.1]),
          (div_le_one kr).mpr ?_⟩
        have jr : (j:ℝ)+1≤k := by exact_mod_cast jp
        linarith [(unit i).2.2]
      · simpa [A,squash,eq] using unit i
    have empty : A.EmptyOf P := by
      intro x hx inside
      have range₀ := inside i₀
      simp only [A,squash,if_pos rfl] at range₀
      obtain ⟨xl,xu⟩ := range₀
      have jlow := (div_lt_iff₀ kr).mp xl
      have jhigh := (lt_div_iff₀ kr).mp xu
      have jt : tag x=j := by
        apply Nat.floor_eq_iff (mul_nonneg kr.le (cube x hx i₀).1) |>.mpr
        constructor <;> linarith [(unit i₀).1,(unit i₀).2.2]
      apply miss (expand x) (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,jt⟩,rfl⟩)
      intro i
      by_cases eq : i=i₀
      · subst i
        simp only [expand,if_pos rfl]
        constructor <;> linarith
      · simpa [A,squash,expand,eq] using inside i
    have vol : A.vol=(1/(k:ℝ))*B.vol := by
      have scales (i : Fin d) : A.hi i-A.lo i=
          (if i=i₀ then 1/(k:ℝ) else 1)*(B.hi i-B.lo i) := by
        by_cases eq : i=i₀ <;> simp [A,squash,eq]
        ring
      simp only [Box.vol,scales,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
    have bound := volume_le_dispersion holds empty
    rw [vol,one_div,←div_eq_inv_mul] at bound
    linarith [(div_le_iff₀ kr).mp bound]

/-- Restrict the configuration to a slab with at most b points and
expand that slab to the full unit cube. -/
theorem extract_slab {d k b : ℕ} (hd : 0<d) (hk : 0<k) (P : Finset (Point d))
    (cube : ∀ x∈P,inCube x) (cap : P.card<k*(b+1)) :
    ∃ Q : Finset (Point d), Q.card≤b ∧ (∀ y∈Q,inCube y) ∧
      dispersion Q≤(k:ℝ)*dispersion P := by
  obtain ⟨j,hj,few⟩ := exists_card_fiber_lt_of_card_lt_mul (f:=slabTag hd k) (s:=P)
    (t:=range k) (n:=b+1) (by simpa using cap)
  exact ⟨_,card_image_le.trans (Nat.le_of_lt_succ few),expand_slab hd hk (mem_range.mp hj) P cube⟩

/-- The slab inequality underlying the Dumitrescu–Jiang transfer. -/
theorem slab_transfer {d n k b : ℕ} (hd : 0<d) (hk : 0<k) (cap : n<k*(b+1)) :
    minDispersion d b≤(k:ℝ)*minDispersion d n := by
  have kr : (0:ℝ)<k := by exact_mod_cast hk
  apply (div_le_iff₀' kr).mp
  unfold minDispersion
  apply le_csInf
  · obtain ⟨P,_,size,cube⟩ := pad_points hd ∅ (by simp) n
    exact ⟨_,P,by simpa using size,cube,rfl⟩
  · rintro _ ⟨P,size,cube,rfl⟩
    obtain ⟨Q,num,unit,disp⟩ := extract_slab hd hk P cube (by simpa [size] using cap)
    exact (div_le_iff₀' kr).mpr ((minDispersion_le_of_card_le hd num unit).trans disp)

end
end EmptyBoxes
