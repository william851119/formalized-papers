import AlmostNets.Coarse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

def tilePoint {q d : ℕ} (H : ℕ) (a : Fin d → Fin (q^H)) (x : Point d) : Point d :=
  fun j ↦ ((a j : ℝ)+x j)/(q:ℝ)^H

def tileEmbedding {q d : ℕ} (hq : 2≤q) (H : ℕ) (P : Finset (Point d))
    (hc : ∀ x∈P, HalfOpenCube x) : ((Fin d → Fin (q^H)) × ↥P) ↪ Point d where
  toFun z := tilePoint H z.1 z.2
  inj' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have p : 0<(q:ℝ)^H := by positivity
    have s j : (a j : ℝ)+x.val j=(b j : ℝ)+y.val j := (div_left_inj' p.ne').mp (congrFun eq j)
    have addr : a=b := by
      funext j
      apply Fin.ext
      have ord (v : Fin (q^H)) (z : ℝ) (inc : z∈Set.Ico 0 1) :
          ⌊(v:ℝ)+z⌋₊=v.val := (Nat.floor_eq_iff (by linarith [inc.1,Nat.cast_nonneg (α:=ℝ) v.val])).mpr
            ⟨by linarith [inc.1],by linarith [inc.2]⟩
      exact (ord _ _ (hc _ x.property j)).symm.trans ((congrArg Nat.floor (s j)).trans (ord _ _ (hc _ y.property j)))
    subst b
    exact Prod.ext rfl (Subtype.ext (funext fun j ↦ add_left_cancel (s j)))

def tiledSet {q d : ℕ} (hq : 2≤q) (H : ℕ) (P : Finset (Point d))
    (hc : ∀ x∈P, HalfOpenCube x) := univ.map (tileEmbedding hq H P hc)

theorem tiledSet_card {q d : ℕ} (hq : 2≤q) (H : ℕ) (P : Finset (Point d))
    (hc : ∀ x∈P, HalfOpenCube x) :
    (tiledSet hq H P hc).card=(q^H)^d*P.card := by simp [tiledSet,Fintype.card_pi]

theorem tiledSet_cube {q d : ℕ} (hq : 2≤q) (H : ℕ) (P : Finset (Point d))
    (hc : ∀ x∈P, HalfOpenCube x) : ∀ x∈tiledSet hq H P hc, HalfOpenCube x := by
  intro y hy j
  obtain ⟨⟨a,x⟩,_,rfl⟩ := Finset.mem_map.mp hy
  have p : 0<(q:ℝ)^H := by positivity
  have lo := (hc _ x.property j).1
  have up := (hc _ x.property j).2
  change ((a j:ℝ)+x.val j)/(q:ℝ)^H ∈ Set.Ico 0 1
  have hi : ((a j:ℕ):ℝ)+1≤(q:ℝ)^H := by exact_mod_cast (a j).isLt
  exact ⟨div_nonneg (by positivity) p.le,(div_lt_one p).mpr (by linarith)⟩

private def insideTile {q k H : ℕ} (hq : 0<q) (a : Fin (q^k)) (s : Fin (q^(H-k))) :
    Fin (q^H) :=
  if h : k≤H then
    ⟨a.val*q^(H-k)+s.val,(Nat.add_lt_add_left s.isLt _).trans_le (by
      have h' := Nat.mul_le_mul_right (q^(H-k)) a.isLt
      simpa [Nat.succ_mul,←pow_add,Nat.add_sub_of_le h] using h')⟩
  else ⟨a.val/q^(k-H),(Nat.div_lt_iff_lt_mul (pow_pos hq _)).mpr (by
    simp [←pow_add,Nat.add_sub_of_le (Nat.le_of_not_ge h)])⟩

private theorem tileInterval {q k H : ℕ} (hq : 0<q) (a : Fin (q^k)) (s : Fin (q^(H-k)))
    (x : ℝ) (hx : x∈Set.Ico 0 1)
    (loc : x ∈ Set.Ico (((a.val%q^(k-H):ℕ):ℝ)/(q:ℝ)^(k-H))
      ((((a.val%q^(k-H):ℕ):ℝ)+1)/(q:ℝ)^(k-H))) :
    ((insideTile hq a s:ℝ)+x)/(q:ℝ)^H ∈ Set.Ico ((a:ℝ)/(q:ℝ)^k) (((a:ℝ)+1)/(q:ℝ)^k) := by
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have pk : 0<(q:ℝ)^k := pow_pos qp _
  rw [Set.mem_Ico,div_le_iff₀ pk,lt_div_iff₀ pk]
  by_cases h : k≤H
  · have p : 0<(q:ℝ)^(H-k) := pow_pos qp _
    have ident : ((insideTile hq a s : ℝ)+x)/(q:ℝ)^H*(q:ℝ)^k = (a:ℝ)+((s:ℝ)+x)/(q:ℝ)^(H-k) := by
      simp only [insideTile,dif_pos h,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      rw [show (q:ℝ)^H = (q:ℝ)^k*(q:ℝ)^(H-k) by rw [←pow_add,Nat.add_sub_of_le h]]
      field_simp
      ring
    rw [ident]
    have upper : (s:ℝ)+1≤(q:ℝ)^(H-k) := by exact_mod_cast s.isLt
    have lo : 0≤((s:ℝ)+x)/(q:ℝ)^(H-k) := div_nonneg (by linarith [hx.1,Nat.cast_nonneg (α:=ℝ) s.val]) p.le
    have up : ((s:ℝ)+x)/(q:ℝ)^(H-k)<1 := (div_lt_one p).mpr (by linarith [hx.2])
    exact ⟨by linarith,by linarith⟩
  · have p : 0<(q:ℝ)^(k-H) := pow_pos qp _
    have ident : ((insideTile hq a s : ℝ)+x)/(q:ℝ)^H*(q:ℝ)^k =
        ((a.val/q^(k-H):ℕ):ℝ)*(q:ℝ)^(k-H)+x*(q:ℝ)^(k-H) := by
      simp only [insideTile,dif_neg h]
      rw [show (q:ℝ)^k=(q:ℝ)^H*(q:ℝ)^(k-H) by rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_not_ge h)]]
      field_simp
    rw [ident]
    have eq : (q:ℝ)^(k-H)*((a.val/q^(k-H):ℕ):ℝ)+((a.val%q^(k-H):ℕ):ℝ)=(a:ℝ) := by
      exact_mod_cast Nat.div_add_mod a.val (q^(k-H))
    exact ⟨by nlinarith only [eq,(div_le_iff₀ p).mp loc.1],
      by nlinarith only [eq,(lt_div_iff₀ p).mp loc.2]⟩

def localBox {q d : ℕ} (hq : 0<q) (H : ℕ) (B : BasicBox q d) : BasicBox q d where
  depth j := B.depth j-H
  address j := ⟨(B.address j).val%q^(B.depth j-H),Nat.mod_lt _ (pow_pos hq _)⟩

private theorem total_depth_sub {d : ℕ} (f : Fin d → ℕ) (H : ℕ) :
    (∑ j, (H-f j)) + (∑ j, f j) = d*H + (∑ j, (f j-H)) := by
  calc
    _ = ∑ j, ((H-f j)+f j) := Finset.sum_add_distrib.symm
    _ = ∑ j, (H+(f j-H)) := by apply sum_congr rfl; intro j _; omega
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem local_level_le {q d n : ℕ} (hq : 0<q) (H : ℕ) (B : BasicBox q d)
    (lev : B.level≤n+H) : (localBox hq H B).level≤n := by
  change (∑ j, (B.depth j-H)) ≤ n
  by_cases small : ∀ j, B.depth j≤H
  · simp [fun j ↦ Nat.sub_eq_zero_of_le (small j)]
  · push_neg at small
    obtain ⟨i,hi⟩ := small
    have at_i := Finset.sum_erase_add univ (fun j ↦ B.depth j-H) (mem_univ i)
    have at_i' := Finset.sum_erase_add univ B.depth (mem_univ i)
    have other := Finset.sum_le_sum (s:=univ.erase i) (fun j _ ↦ Nat.sub_le (B.depth j) H)
    change (∑ j, B.depth j)≤n+H at lev
    dsimp only at at_i at_i' other
    omega

private theorem insideTile_injective {q k H : ℕ} (hq : 0<q) (a : Fin (q^k)) :
    Function.Injective (insideTile (H:=H) hq a) := by
  intro u v eq
  by_cases h : k≤H
  · have eq' := congrArg Fin.val eq
    simp [insideTile,h] at eq'
    exact Fin.ext eq'
  · have ub := u.isLt
    have vb := v.isLt
    simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)] at ub vb
    exact Fin.ext (by omega)

/-- A basic cell of total depth at most n+H retains the expected lower count
when the original net is replicated across the q^H tiles in each coordinate. -/
theorem tiled_cell_lower {q d n : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (hd : 0<d) (H : ℕ)
    (hc : ∀ x∈P, HalfOpenCube x) (B : BasicBox q d) (lev : B.level≤n+H) :
    (q:ℝ)^n*((q:ℝ)^H)^d*((1-ε)*m) ≤ (q:ℝ)^B.level*(B.count (tiledSet hq H P hc)) := by
  classical
  let hp : 0<q := by omega
  let L := localBox hp H B
  let T := ∀ j : Fin d, Fin (q^(H-B.depth j))
  let S := P.filter (·∈L.carrier)
  let G := (tiledSet hq H P hc).filter (·∈B.carrier)
  let copy (z : T × ↥S) : (Fin d → Fin (q^H)) × ↥P :=
    ⟨fun j ↦ insideTile hp (B.address j) (z.1 j),⟨z.2.val,(mem_filter.mp z.2.property).1⟩⟩
  let f (z : T × ↥S) : ↥G :=
    ⟨tileEmbedding hq H P hc (copy z),mem_filter.mpr ⟨mem_map.mpr ⟨copy z,mem_univ _,rfl⟩,
     fun j ↦ tileInterval hp (B.address j) (z.1 j) (z.2.val j)
        (hc _ (mem_filter.mp z.2.property).1 j) ((mem_filter.mp z.2.property).2 j)⟩⟩
  have inj : Function.Injective f := by
    intro z w e
    have cp := (tileEmbedding hq H P hc).injective (congrArg Subtype.val e)
    apply Prod.ext
    · exact funext fun j ↦ insideTile_injective hp (B.address j) (congrFun (congrArg Prod.fst cp) j)
    · have ex : (copy z).2 = (copy w).2 := congrArg Prod.snd cp
      exact Subtype.ext (congrArg (fun x : ↥P ↦ x.val) ex)
  let C := ∑ j, (H-B.depth j)
  have cnt : q^C * L.count P ≤ B.count (tiledSet hq H P hc) := by
    simpa only [T,Fintype.card_prod,Fintype.card_pi,Fintype.card_coe,Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum] using Fintype.card_le_of_injective f inj
  have c : (q:ℝ)^C*(L.count P:ℝ) ≤ B.count (tiledSet hq H P hc) := by exact_mod_cast cnt
  have ll : L.level≤n := local_level_le hp H B lev
  have dep : C+B.level=d*H+L.level := total_depth_sub B.depth H
  have e : B.level+C+(n-L.level)=n+H*d := by rw [Nat.mul_comm H d]; omega
  have cl := (coarse_bounds net hp hd L ll).1
  calc
    _ = (q:ℝ)^B.level*((q:ℝ)^C*((q:ℝ)^(n-L.level)*((1-ε)*m))) := by
      rw [←pow_mul,←mul_assoc,←pow_add,←e,pow_add,pow_add]
      ring
    _ ≤ (q:ℝ)^B.level*((q:ℝ)^C*(L.count P:ℝ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left c (by positivity)

end
end AlmostNets
