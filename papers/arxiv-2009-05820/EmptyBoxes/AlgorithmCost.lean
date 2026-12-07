import EmptyBoxes.FirstStage
import EmptyBoxes.Consecutive
import EmptyBoxes.BudgetWork

namespace EmptyBoxes
open Finset

/-- Cache each row's hitting windows along with its label so that scoring a left
endpoint never reevaluates the representative or loses multiplicities. -/
def cacheRow {τ : Type*} (W : τ→Finset ℕ) : τ ↪ τ × Finset ℕ :=
  ⟨fun t => (t,W t),fun _ _ eq => congrArg Prod.fst eq⟩

theorem greedy_cached {τ : Type*} [DecidableEq τ] (W : τ→Finset ℕ) (M : ℕ)
    (R : Finset τ) (k : ℕ) :
    greedy Prod.snd M (R.map (cacheRow W)) k =
      ((greedy W M R k).1,(greedy W M R k).2.map (cacheRow W)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let z := greedy W M R k
    have eqScore : hitScore Prod.snd (z.2.map (cacheRow W))=hitScore W z.2 := by
      funext x
      simp only [hitScore,filter_map,cacheRow,Function.Embedding.coeFn_mk,card_map,Function.comp_apply]
    by_cases h : z.2=∅
    · simp only [greedy,ih,←show z=greedy W M R k from rfl,h,map_empty,if_true]
    · simp only [greedy,ih,←show z=greedy W M R k from rfl,map_eq_empty,h,if_false,eqScore,filter_map]
      rfl

set_option synthInstance.maxSize 512 in
/-- Store the representatives and their hitting windows once before scoring.
The outer finite sweep constructs exactly the starts of `preprocess`. -/
def cachedStarts {d : ℕ} (p : Fin d → ℕ) : Finset ℕ :=
  (greedy (τ:=(TypeCode (∏ i,p i) × Descriptor p) × Finset ℕ) Prod.snd (2*(∏ i,p i)^15) ((candidates p).map (cacheRow windowsFor))
    (900*(∏ i,p i)^4)).1

theorem cachedStarts_eq {d : ℕ} (p : Fin d → ℕ) : cachedStarts p=preprocess p :=
  congrArg Prod.fst (greedy_cached windowsFor (2*(∏ i,p i)^15) (candidates p) (900*(∏ i,p i)^4))

/-- Number of elementary table probes in the full preprocessing sweeps,
charging one digit test for each coordinate of each descriptor and residue,
one cell per rounded progression slot, and every pair of slots when building
its hitting-window table. For greedy scoring the charge includes two full
target scans per possible best index and a further scan to delete hits.
A cached row membership is allowed a linear scan through its slots. -/
def preprocessingProbes {d : ℕ} (p : Fin d → ℕ) : ℕ :=
  let g := ∏ i,p i
  let L := Fintype.card (Descriptor p)
  let C := Fintype.card (TypeCode g × Descriptor p)
  let M := 2*g^15
  L*g^3*(d+1) + C*(M*(d+1)+M*M) + 900*g^4*(2*M+1)*C*(M+1)

theorem preprocessing_bound {d : ℕ} (p : Fin d → ℕ) (hg : 16≤∏ i,p i) :
    preprocessingProbes p≤20000*(d+1)*(∏ i,p i)^62 := by
  let g := ∏ i,p i
  have h1 : 1≤g := by change 16≤g at hg; omega
  let C := Fintype.card (TypeCode g × Descriptor p)
  have c : C≤g^28 := claim9 p hg
  unfold preprocessingProbes
  rw [descriptor_card]
  change g^12*g^3*(d+1)+C*(2*g^15*(d+1)+(2*g^15)*(2*g^15))+
    900*g^4*(2*(2*g^15)+1)*C*(2*g^15+1)≤_
  have g15 : 1≤g^15 := one_le_pow₀ h1
  have cost : 900*g^4*(2*(2*g^15)+1)*C*(2*g^15+1)≤13500*g^62 := by
    calc _ ≤ 900*g^4*(5*g^15)*g^28*(3*g^15) := by gcongr <;> omega
         _ = _ := by ring
  have mid : C*(2*g^15*(d+1)+(2*g^15)*(2*g^15))≤2*g^43*(d+1)+4*g^58 := by
    calc _ ≤ g^28*(2*g^15*(d+1)+(2*g^15)*(2*g^15)) := by gcongr
         _ = _ := by ring
  calc _ ≤ g^15*(d+1)+(2*g^43*(d+1)+4*g^58)+13500*g^62 :=
            Nat.add_le_add (Nat.add_le_add (by rw [←pow_add]) mid) cost
       _ ≤ g^62*(d+1)+(2*g^62*(d+1)+4*g^62)+13500*g^62 := by gcongr <;> decide
       _ ≤ _ := by
         change _≤20000*(d+1)*g^62
         generalize g^62=w
         nlinarith [Nat.zero_le (d*w)]

/-- For the paper's prime bases, the entire dimension-only preprocessing is
bounded by a quantity of the form d^(O(d)). -/
theorem preprocessing_dimension {d : ℕ} (hd : 3≤d) :
    preprocessingProbes (basePrime d) ≤ 20000*d^(187*d) := by
  have total := prod_le_prod' (s:=univ) (fun (i : Fin d) _ => (show 3≤basePrime d i by have := basePrime_large hd i; omega))
  simp only [prod_const,card_univ,Fintype.card_fin] at total
  have hg : 16≤∏ i,basePrime d i := (show 16≤3^(3:ℕ) by decide).trans ((Nat.pow_le_pow_right (by decide) hd).trans total)
  have base := preprocessing_bound (basePrime d) hg
  have g := prod_le_prod' (s:=univ) (fun i _ => basePrime_le_cube hd i)
  simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul] at g
  have d1 : 1≤d := by omega
  have count : d+1≤d^d := by
    calc _ ≤ d^2 := by nlinarith
         _ ≤ _ := Nat.pow_le_pow_right d1 (by omega)
  calc _ ≤ _ := base
       _ ≤ 20000*d^d*(d^(3*d))^62 := by gcongr
       _ = _ := by rw [←pow_mul,mul_assoc,←pow_add]; congr 2; omega

/-- Online coordinate digit visits, with repeated attempts charged separately
even if some intervals overlap or translated points coincide. -/
def coordinateVisits {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) (s : ℕ) : ℕ :=
  ∑ x∈preprocess p, ∑ i,
    let m := s*x
    let len := 2*s*(∏ j,p j)^8
    (digitStats (p i) (hp i).one_lt m).1+
      (blockFrom (p i) (hp i).one_lt m (radical (p i) (hp i).one_lt m) len).2

theorem coordinateVisits_bound {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i,(p i).Prime) {s : ℕ}
    (hs : 0<s) (hg : 16≤∏ i,p i) : (coordinateVisits p hp s:ℝ) ≤
      6*d*(900*Real.log ((∏ i,p i:ℕ):ℝ))*budget (∏ i,p i) s := by
  let g := ∏ i,p i
  let L := 2*s*g^8
  have pos : 0<g := prod_pos (fun i _ => (hp i).pos)
  have spec := preprocess_spec p hg
  have work : coordinateVisits p hp s≤(preprocess p).card*(d*(6*L)) := by
    unfold coordinateVisits
    calc _ ≤ ∑ x∈preprocess p, ∑ _i : Fin d, 6*L := by
          apply sum_le_sum
          intro x hx
          exact sum_le_sum (fun i _ => generated_block_cost (hp i).one_lt pos hs (spec.2.1 x hx))
         _ = _ := by simp
  calc _ ≤ ((preprocess p).card:ℝ)*(d*(6*(L:ℝ))) := by exact_mod_cast work
       _ ≤ (900*(g:ℝ)^3*Real.log g)*(d*(6*(L:ℝ))) := by gcongr; exact spec.1
       _ = _ := by dsimp [L,g,budget]; push_cast; ring

end EmptyBoxes
