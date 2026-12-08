import EvenDegeneracy.Random.Switching
import EvenDegeneracy.Random.BadGap
import EvenDegeneracy.Random.FairParity

namespace EvenDegeneracy.Random.Bipartite
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {n m : ℕ}

def degreeVector (x : Graph n m) : Fin n ⊕ Fin m → Bit := Sum.elim (rows x) (cols x)

theorem good_fiber_mass {p : ℝ} (hp : 0≤p) (hq : p≤1) (side : Fin n→ℕ) (s : Fin n→Bit) (t : Fin (m+1)→Bit)
    (par : (∑i,t i)=∑a,s a) :
    let P := iidBits p hp hq (Fin n × Fin (m+1))
    let D (x : Graph n (m+1)) := separated side x ∧ rows x=s
    prob P (fun x=>cols x=t ∧ D x)=(1/(2:ℝ)^m)*prob P D := by
  dsimp only
  let P := iidBits p hp hq (Fin n × Fin (m+1))
  let D (x : Graph n (m+1)) := separated side x ∧ rows x=s
  by_cases pos : 0<prob P D
  · have h := claim3_19 hp hq side s pos t
    rw [prob_push,prob_condition,if_pos par,Fintype.card_fin,pow_succ] at h
    apply (div_eq_iff pos.ne').mp
    convert h using 1
    ring
  · have zero := le_antisymm (le_of_not_gt pos) (prob_nonneg P D)
    change prob P (fun x=>cols x=t ∧ D x)=_*prob P D
    rw [zero,mul_zero]
    exact le_antisymm ((prob_mono P _ D (fun _ h=>h.2)).trans_eq zero) (prob_nonneg ..)

theorem joint_sandwich {p β : ℝ} (hp : 0≤p) (hq : p≤1) (side : Fin n→ℕ) (s : Fin n→Bit) (t : Fin (m+1)→Bit)
    (par : (∑i,t i)=∑a,s a)
    (live : 0<prob (iidBits p hp hq _) (fun x : Graph n (m+1)=>rows x=s))
    (bad : prob (condition (iidBits p hp hq _) (fun x : Graph n (m+1)=>rows x=s) live)
      (fun x=>¬separated side x) ≤ β) :
    let P := iidBits p hp hq (Fin n × Fin (m+1))
    let R := prob P (fun x=>rows x=s)
    let J := prob P (fun x=>rows x=s ∧ cols x=t)
    R*((1-β)/2^m) ≤ J ∧ J ≤ R*(1/2^m+β) := by
  let P := iidBits p hp hq (Fin n × Fin (m+1))
  let R (x : Graph n (m+1)) := rows x=s
  let S := separated (m:=m) side
  let J (x : Graph n (m+1)) := rows x=s ∧ cols x=t
  let B := prob P (fun x=>¬S x ∧ R x)
  let D := prob P (fun x=>S x ∧ R x)
  let H := prob P (fun x=>cols x=t ∧ (S x ∧ R x))
  have bnd : B≤β*prob P R := by
    apply (div_le_iff₀ live).mp
    exact (prob_condition P R (fun x=>¬S x) live) ▸ bad
  have splitE : D+B=prob P R := by
    simpa only [D,B,and_comm] using prob_add_compl P S R
  have hf : H=(1/(2:ℝ)^m)*D := good_fiber_mass hp hq side s t par
  have low : H≤prob P J := prob_mono P _ _ (fun _ h=>⟨h.2.2,h.1⟩)
  have high : prob P J≤H+B := by
    rw [←prob_add_compl P S J]
    exact add_le_add (prob_mono P _ _ (fun _ h=>⟨h.1.2,h.2,h.1.1⟩))
      (prob_mono P _ _ (fun _ h=>⟨h.2,h.1.1⟩))
  have inv : 0≤1/(2:ℝ)^m := by positivity
  have dupper : D≤prob P R := prob_mono P _ _ (fun _ h=>h.2)
  change prob P R*((1-β)/2^m)≤prob P J ∧ prob P J≤prob P R*(1/2^m+β)
  rw [hf] at low high
  constructor
  · calc
      _ = (1/(2:ℝ)^m)*(prob P R-β*prob P R) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith : prob P R-β*prob P R≤D) inv).trans low
  · nlinarith [mul_le_mul_of_nonneg_left dupper inv]

end
end EvenDegeneracy.Random.Bipartite
