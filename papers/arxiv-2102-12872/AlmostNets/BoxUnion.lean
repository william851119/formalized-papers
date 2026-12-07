import AlmostNets.Tiling

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

def openBox {d : ℕ} (a b : Fin d → ℝ) : Set (Point d) := {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

def boxPoints {d : ℕ} (Q : Finset (Point d)) (a b : Fin d → ℝ) := Q.filter (·∈openBox a b)

private theorem same_address {q j : ℕ} (hq : 0<q) {u v : Fin (q^j)} {x : ℝ}
    (hu : x∈Set.Ico ((u:ℝ)/(q:ℝ)^j) (((u:ℝ)+1)/(q:ℝ)^j))
    (hv : x∈Set.Ico ((v:ℝ)/(q:ℝ)^j) (((v:ℝ)+1)/(q:ℝ)^j)) : u=v := by
  have p : 0<(q:ℝ)^j := pow_pos (Nat.cast_pos.mpr hq) _
  have a : (u:ℝ)<(v:ℝ)+1 := ((div_le_iff₀ p).mp hu.1).trans_lt ((lt_div_iff₀ p).mp hv.2)
  have b : (v:ℝ)<(u:ℝ)+1 := ((div_le_iff₀ p).mp hv.1).trans_lt ((lt_div_iff₀ p).mp hu.2)
  apply Fin.ext
  have aa : u.val<v.val+1 := by exact_mod_cast a
  have bb : v.val<u.val+1 := by exact_mod_cast b
  omega

theorem mesh_cells_count {q d : ℕ} (hq : 0<q) (k : Fin d → ℕ) (A : ∀ i, Finset (Fin (q^k i)))
    (a b : Fin d → ℝ) (inside : ∀ i t, t∈A i → Set.Ico ((t:ℝ)/(q:ℝ)^k i) (((t:ℝ)+1)/(q:ℝ)^k i) ⊆ Set.Ioo (a i) (b i))
    (Q : Finset (Point d)) :
    (∑ z : (∀ i, ↥(A i)), (BasicBox.mk k (fun i ↦ (z i).val)).count Q) ≤ (boxPoints Q a b).card := by
  let C (z : ∀ i, ↥(A i)) : BasicBox q d := ⟨k,fun i ↦ (z i).val⟩
  let E (z : ∀ i, ↥(A i)) := Q.filter (·∈(C z).carrier)
  let f (z : Σ v, ↥(E v)) : ↥(boxPoints Q a b) := ⟨z.2.val,mem_filter.mpr
    ⟨(mem_filter.mp z.2.property).1,fun i ↦ inside i (z.1 i).val (z.1 i).property ((mem_filter.mp z.2.property).2 i)⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ e
    have eq : x.val=y.val := congrArg Subtype.val e
    have cx := (mem_filter.mp x.property).2
    have cy := (mem_filter.mp y.property).2
    have uv : u=v := funext fun i ↦ Subtype.ext (same_address hq (cx i) (eq ▸ cy i))
    subst v
    exact congrArg (Sigma.mk u) (Subtype.ext eq)
  simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem tiled_box_from_mesh {q d n : ℕ} {m ε η : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (hd : 0<d) (hm : 0≤m) (he : ε≤1)
    (H : ℕ) (hc : ∀ x∈P, HalfOpenCube x) (a b : Fin d → ℝ)
    (k : Fin d → ℕ) (A : ∀ i, Finset (Fin (q^k i))) (lev : (∑ i,k i)≤n+H)
    (inside : ∀ i t, t∈A i → Set.Ico ((t:ℝ)/(q:ℝ)^k i) (((t:ℝ)+1)/(q:ℝ)^k i) ⊆ Set.Ioo (a i) (b i))
    (volume : (1-η)*(q:ℝ)^(∑ i,k i) ≤ (q:ℝ)^n*∏ i, ((A i).card:ℝ)) :
    (1-η)*(1-ε)*(((q:ℝ)^H)^d*m) ≤ (boxPoints (tiledSet hq H P hc) a b).card := by
  classical
  let Q := tiledSet hq H P hc
  let C (z : ∀ i, ↥(A i)) : BasicBox q d := ⟨k,fun i ↦ (z i).val⟩
  let G : ℝ := (q:ℝ)^(∑ i,k i)
  let w : ℝ := ((q:ℝ)^H)^d*((1-ε)*m)
  have wp : 0≤w := mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr he) hm)
  have gp : 0<G := by dsimp [G]; positivity
  have one (z : ∀ i, ↥(A i)) : (q:ℝ)^n*w ≤ G*((C z).count Q:ℝ) := by
    simpa only [w,mul_assoc] using tiled_cell_lower net hq hd H hc (C z) lev
  have mesh := mesh_cells_count (by omega : 0<q) k A a b inside Q
  have c : (∑ z, ((C z).count Q:ℝ)) ≤ (boxPoints Q a b).card := by exact_mod_cast mesh
  have sums := sum_le_sum (s:=univ) (fun z _ ↦ one z)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_pi,Fintype.card_coe,
    Nat.cast_prod,←Finset.mul_sum] at sums
  have endpt := sums.trans (mul_le_mul_of_nonneg_left c gp.le)
  have first := mul_le_mul_of_nonneg_right volume wp
  apply le_of_mul_le_mul_left (a:=G) _ gp
  change G*((1-η)*(1-ε)*(((q:ℝ)^H)^d*m)) ≤ G*((boxPoints Q a b).card:ℝ)
  calc
    _ = ((1-η)*G)*w := by dsimp only [w]; ring
    _ ≤ ((q:ℝ)^n*∏ i, ((A i).card:ℝ))*w := first
    _ ≤ _ := by linarith only [endpt]

end
end AlmostNets
