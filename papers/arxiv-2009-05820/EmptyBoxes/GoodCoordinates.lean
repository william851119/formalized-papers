import EmptyBoxes.Shrink

namespace EmptyBoxes
noncomputable section
open scoped Classical

/-- One coordinate of a good box, contained strictly within the original
interval. The local coordinates use the three extra digits of Definition 5. -/
structure GoodCoordinate (p : ℕ) (s u : ℝ) where
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  address : a<p^k
  span : b<c
  top : c≤p^3
  left : s<(a:ℝ)/(p:ℝ)^k+(b:ℝ)/(p:ℝ)^(k+3)
  right : (a:ℝ)/(p:ℝ)^k+(c:ℝ)/(p:ℝ)^(k+3)<u
  fraction : (1-2/(p:ℝ))*(u-s)≤((c:ℝ)-b)/(p:ℝ)^(k+3)

theorem good_coordinate {p : ℕ} (hp : 3≤p) {s u : ℝ} (s0 : 0≤s) (su : s<u)
    (u1 : u≤1) (clean : ¬BadInterval p s u) : Nonempty (GoodCoordinate p s u) := by
  obtain ⟨g⟩ := shrink_next_mesh hp s0 su u1
  let k := g.t-2
  let a := ⌊s*(p:ℝ)^k⌋₊
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have pk : 0<(p:ℝ)^k := pow_pos pp _
  have lower : (a:ℝ)/(p:ℝ)^k≤s := (div_le_iff₀ pk).mpr (Nat.floor_le (mul_nonneg s0 pk.le))
  have next : s<((a:ℝ)+1)/(p:ℝ)^k := (lt_div_iff₀ pk).mpr (Nat.lt_floor_add_one _)
  have address : a<p^k := by
    apply (Nat.floor_lt (mul_nonneg s0 pk.le)).mpr
    push_cast
    simpa using mul_lt_mul_of_pos_right (su.trans_le u1) pk
  have upper : u≤((a:ℝ)+1)/(p:ℝ)^k := by
    by_cases kz : k=0
    · have az : a=0 := by simpa [kz] using address
      simpa [kz,az] using u1
    · by_contra! cross
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero kz
      have lev : g.t=k+2 := by dsimp [k] at *; omega
      have mesh := g.scale
      rw [lev,show k+2=(k+1)+1 by omega,pow_succ] at mesh
      have product : (u-s)*(p:ℝ)^(k+1)<1 := by
        apply (mul_lt_mul_iff_of_pos_right pp).mp
        linarith only [mesh]
      apply clean
      refine ⟨l,a+1,?_,?_,?_⟩
      · simpa only [show l+1=k by omega,Nat.cast_add,Nat.cast_one] using next.le
      · simpa only [show l+1=k by omega,Nat.cast_add,Nat.cast_one] using cross
      · rw [show l+2=k+1 by omega]
        exact (lt_div_iff₀ (pow_pos pp _)).mpr (by linarith)
  let r := k+3-(g.t+1)
  have level : k+3=g.t+1+r := by dsimp [r,k]; omega
  let D := (p:ℝ)^(k+3)
  have dp : 0<D := pow_pos pp _
  let X := g.a*p^r
  let Y := g.b*p^r
  have decomp (z : ℕ) : ((z*p^r:ℕ):ℝ)/D=(z:ℝ)/(p:ℝ)^(g.t+1) := by
    dsimp [D]; rw [level,pow_add]; push_cast; field_simp
  have left : s < (X:ℝ)/D := by rw [show (X:ℝ)/D=_ from decomp g.a]; exact g.left
  have right : (Y:ℝ)/D<u := by rw [show (Y:ℝ)/D=_ from decomp g.b]; exact g.right
  have base (z : ℕ) : (z:ℝ)/(p:ℝ)^k= ((z*p^3:ℕ):ℝ)/D := by
    simp [D,pow_add,field]
  have low : a*p^3≤X := by
    have h := lower.trans left.le
    rw [base] at h
    exact_mod_cast (div_le_div_iff_of_pos_right dp).mp h
  have hi : Y≤(a+1)*p^3 := by
    have h := right.le.trans upper
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,base] at h
    exact_mod_cast (div_le_div_iff_of_pos_right dp).mp h
  have xy : X<Y := Nat.mul_lt_mul_of_pos_right g.span (pow_pos (by omega) _)
  let b := X-a*p^3
  let c := Y-a*p^3
  have lift (z : ℕ) (h : a*p^3≤z) :
      (a:ℝ)/(p:ℝ)^k+((z-a*p^3:ℕ):ℝ)/D=(z:ℝ)/D := by
    rw [base,Nat.cast_sub h]
    ring
  have lb := lift X low
  have ub := lift Y (low.trans xy.le)
  refine ⟨⟨k,a,b,c,address,by dsimp [b,c]; omega,by dsimp [c]; rw [Nat.add_mul,one_mul] at hi; omega,
    lb ▸ left,ub ▸ right,?_⟩⟩
  have frac := g.fraction
  rw [sub_div,←decomp,←decomp] at frac
  rw [show (p:ℝ)^(k+3)=D by rfl,sub_div]
  dsimp only [b,c]
  linarith only [frac,lb,ub]

end
end EmptyBoxes
