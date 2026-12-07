import ConvexHoles.PrefixCounts
import ConvexHoles.Sandwich

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

def goodParameter (D : ℕ) (T ε : ℝ) : ℕ :=
  ⌊(2:ℝ)^D*((1+ε)*T)-2*((1-ε)*T)+2⌋₊

private theorem prepend_matches {d m : ℕ} (Y : Finset (BinaryPoint (d+1) m))
    (p : Prefix) (a : Fin d → Prefix) (x : BinaryPoint (d+1) m) :
    x ∈ prefixCell Y (Fin.cons p a) ↔ x∈Y ∧ p.Matches (x 0) ∧ ∀ i, (a i).Matches (x i.succ) := by
  simp [prefixCell, Fin.forall_fin_succ]

private theorem prepend_depth {d : ℕ} (p : Prefix) (a : Fin d → Prefix) :
    (∑ i, ((Fin.cons p a : Fin (d+1) → Prefix) i).len) = p.len + ∑ i, (a i).len := by simp [Fin.sum_univ_succ]

/-- Proposition 12. Binary almost nets in dimension D=d+1 satisfy the
good-set condition at the floor of the bound printed in the paper. -/
theorem proposition_twelve {d m n : ℕ} (hd : 1≤d) {Y : Finset (BinaryPoint (d+1) m)}
    {T ε : ℝ} (net : BinaryAlmostNet Y n T ε) : IsGood Y (goodParameter (d+1) T ε) := by
  classical
  refine ⟨net.injective, ?_⟩
  intro a Z sub card parents
  let U := (1+ε)*T
  let L := (1-ε)*T
  let cap := (2:ℝ)^d*U
  have lp : 0 < L := mul_pos (sub_pos.mpr net.small) net.positive
  have lu : L ≤ U := mul_le_mul_of_nonneg_right (by linarith [net.nonneg]) net.positive.le
  have weight : (2:ℝ) ≤ (2:ℝ)^d := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd)
  have capacity : 2*L ≤ cap := mul_le_mul (le_refl _) lu (by positivity) (by norm_num) |>.trans
    (mul_le_mul_of_nonneg_right weight (lp.le.trans lu))
  have large : 2*(cap-L+1) < (Z.card:ℝ) := by
    have h := Nat.lt_floor_add_one ((2:ℝ)^(d+1)*U-2*L+2)
    rw [card, Nat.cast_add, Nat.cast_one]
    change _ < (⌊(2:ℝ)^(d+1)*U-2*L+2⌋₊:ℝ)+1
    calc
      2*(cap-L+1) = (2:ℝ)^(d+1)*U-2*L+2 := by dsimp [cap]; rw [pow_succ]; ring
      _ < _ := h
  let par i := (a i).parent
  let k := ∑ i, (a i).len
  let k₀ := ∑ i, (par i).len
  have gap : k ≤ k₀+d := by
    have step i : (a i).len ≤ (par i).len+1 := by change _≤(a i).len-1+1; omega
    simpa [k,k₀,sum_add_distrib] using sum_le_sum (s:=univ) (fun i _ => step i)
  have rootSet : Z ⊆ prefixCell Y (Fin.cons Prefix.empty par) := by
    intro x hx
    exact (prepend_matches ..).mpr ⟨sub hx,Prefix.empty_matches _,parents x hx⟩
  have room : k<n := by
    by_contra! short
    have upper := cell_upper_all net (Fin.cons Prefix.empty par)
    rw [prepend_depth] at upper
    change _ ≤ (2:ℝ)^(n-(0+k₀))*U at upper
    have expbound : n-(0+k₀)≤d := by omega
    have restricted : (Z.card:ℝ) ≤ (prefixCell Y (Fin.cons Prefix.empty par)).card := by
      exact_mod_cast card_le_card rootSet
    have bound := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) expbound) (lp.le.trans lu)
    change _ ≤ cap at bound
    linarith
  let r := n-k
  have rm : r≤m := (Nat.sub_le _ _).trans (net_level_le_word net)
  let key (z : BinaryPoint (d+1) m) := (z 0).val
  let group (z : BinaryPoint (d+1) m) := key z / 2^(m-r)
  have valid z : group z < 2^r := (Prefix.ofWord r rm (z 0)).addr.isLt
  let bin (tail : Fin d → Prefix) (j : ℕ) := if ok : j < 2^r then
    prefixCell Y (Fin.cons (⟨r,⟨j,ok⟩⟩ : Prefix) tail) else ∅
  let C := bin par
  let G := bin a
  have membership (tail : Fin d → Prefix) (j : ℕ) (z : BinaryPoint (d+1) m) :
      z ∈ bin tail j ↔ z∈Y ∧ group z=j ∧ ∀ i, (tail i).Matches (z i.succ) := by
    by_cases ok : j<2^r
    · simp only [bin,dif_pos ok,prepend_matches,Prefix.Matches,rm,true_and]
      rfl
    · have neq : group z ≠ j := fun eq => ok (eq ▸ valid z)
      simp [bin,ok,neq]
  have cover z (hz : z∈Z) : z∈C (group z) := (membership ..).mpr ⟨sub hz,rfl,parents z hz⟩
  have inner j : G j ⊆ C j := by
    intro y hy
    obtain ⟨hy,addr,hp⟩ := (membership ..).mp hy
    exact (membership ..).mpr ⟨hy,addr,fun i => Prefix.matches_parent (hp i)⟩
  have address j y (hy : y∈G j) : group y=j := ((membership ..).mp hy).2.1
  have counts z (_hz : z∈Z) : ((C (group z)).card:ℝ)≤cap ∧ L≤(G (group z)).card := by
    have ok := valid z
    let p : Prefix := ⟨r,⟨group z,ok⟩⟩
    have depth : (∑ i, ((Fin.cons p a : Fin (d+1) → Prefix) i).len)=n := by rw [prepend_depth]; change n-k+k=n; omega
    have lower := (net.boxes (Fin.cons p a) depth.le).1
    rw [depth,Nat.sub_self,pow_zero,one_mul] at lower
    have upper := cell_upper_all net (Fin.cons p par)
    rw [prepend_depth] at upper
    have expbound : n-(r+k₀)≤d := by dsimp only [r]; omega
    have lim := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) expbound)
      (lp.le.trans lu)
    simp only [C,G,bin,dif_pos ok]
    exact ⟨upper.trans lim,lower⟩
  have inj : Set.InjOn key (Z : Set _) := by
    intro x hx y hy eq
    exact net.injective 0 (sub hx) (sub hy) (Fin.ext eq)
  obtain ⟨j,y,hy,x,hx,z,hz,left,right⟩ := sandwich_bins Z key group C G lp capacity large
    (fun h => Nat.div_le_div_right h) inj cover inner address counts
  have good := (membership ..).mp hy
  exact ⟨y,good.1,good.2.2,x,hx,z,hz,left,right⟩

end
end ConvexHoles
