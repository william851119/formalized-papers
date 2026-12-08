import EvenDegeneracy.RemovalTailWords
import EvenDegeneracy.InitialRounds

namespace EvenDegeneracy.UW.Schedule
open Finset Random Real Concentration CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (D : Schedule V s)

def Far (a : ℕ) (threshold : ℝ) (G : SimpleGraph V) (k : ℕ) :=
  ∃x : Fin k→Bit, Matches a (D.history (a+k) G) x ∧ threshold≤|deviation x|

def FailedAt (cap : ℝ) (G : SimpleGraph V) (i : Fin D.targets.length) :=
  Succeeds (D.history i.val G) ∧ ((helpers (D.history i.val G)).length:ℝ)≤cap ∧
    (D.next i.isLt G).move=.failed

def Within (a : ℕ) (threshold : ℝ) (G : SimpleGraph V) :=
  Succeeds (D.history D.targets.length G) ∧
    |((helpers (D.history D.targets.length G)).length:ℝ)-(D.targets.length:ℝ)/2|≤threshold+a/2

omit [Fintype V] [LinearOrder V] in
private theorem initial_count (tr : List (Round V)) (a : ℕ) :
    ((helpers (tr.take a)).length:ℝ)≤a := by
  exact_mod_cast (List.length_filterMap_le _ _).trans (List.length_take_le ..)

/-- If no previously completed U-prefix is far from half, the accumulated
helpers stay below the threshold on which the conditional failure bound is available. -/
theorem good_prefix_count {G : SimpleGraph V} {a t : ℕ} (ha : a≤D.targets.length)
    (ht : t≤D.targets.length) (ok : Succeeds (D.history t G)) {T cap : ℝ} (nonneg : 0≤T)
    (room : (a:ℝ)+(D.targets.length-a:ℕ)/2+T≤cap)
    (near : ∀k≤D.targets.length-a,¬D.Far a T G k) : ((helpers (D.history t G)).length:ℝ)≤cap := by
  by_cases start : t<a
  · have len := D.history_length ht ok
    have c : (helpers (D.history t G)).length≤a := (List.length_filterMap_le _ _).trans (by omega)
    have c' : ((helpers (D.history t G)).length:ℝ)≤a := by exact_mod_cast c
    linarith [Nat.cast_nonneg (α:=ℝ) (D.targets.length-a)]
  · let k := t-a
    have eq : a+k=t := by dsimp [k]; omega
    obtain ⟨x,m⟩ := matches_exists a k (D.history t G) ok ((D.history_length ht ok).trans eq.symm)
    have notFar := near k (by dsimp [k]; omega)
    have dev : |deviation x|<T := lt_of_not_ge (fun h=>notFar ⟨x,eq ▸ m,h⟩)
    have count : ((helpers (D.history t G)).length:ℝ)=(helpers ((D.history t G).take a)).length+
        ((univ.filter fun i=>x i=1).card:ℝ) := by exact_mod_cast match_helper_count a _ m
    have cut : (k:ℝ)≤(D.targets.length-a:ℕ) := by exact_mod_cast (show k≤D.targets.length-a by dsimp [k]; omega)
    rw [deviation_eq_count] at dev
    linarith [initial_count (D.history t G) a,(abs_lt.mp dev).2]

theorem within_of_good {a : ℕ} (ha : a≤D.targets.length) (G : SimpleGraph V)
    {T cap : ℝ} (nonneg : 0≤T) (room : (a:ℝ)+(D.targets.length-a:ℕ)/2+T≤cap)
    (near : ∀ k≤D.targets.length-a,¬D.Far a T G k) (survive : ∀ i,¬D.FailedAt cap G i) :
    D.Within a T G := by
  have all (t : ℕ) (ht : t≤D.targets.length) : Succeeds (D.history t G) := by
    induction t with
    | zero => simp [history,trace,Succeeds]
    | succ t ih =>
      have lt : t<D.targets.length := by omega
      have ok := ih lt.le
      have c := D.good_prefix_count ha lt.le ok nonneg room near
      have next : (D.next lt G).move≠.failed := fun h=>survive ⟨t,lt⟩ ⟨ok,c,h⟩
      rw [D.history_succ lt,if_pos ok]
      intro r hr
      rcases List.mem_append.mp hr with old|last
      · exact ok r old
      · simp only [List.mem_singleton] at last
        exact last ▸ next
  let k := D.targets.length-a
  have eq : a+k=D.targets.length := by dsimp [k]; omega
  have ok := all _ le_rfl
  obtain ⟨x,m⟩ := matches_exists a k _ ok ((D.history_length le_rfl ok).trans eq.symm)
  have dev : |deviation x|≤T := le_of_lt (lt_of_not_ge (fun h=>near k le_rfl ⟨x,eq ▸ m,h⟩))
  rw [deviation_eq_count] at dev
  have ht := prefix_tolerance (Nat.cast_nonneg (α:=ℝ) ((helpers ((D.history D.targets.length G).take a)).length))
    (initial_count (D.history D.targets.length G) a) dev
  have count : ((helpers (D.history D.targets.length G)).length:ℝ)=(helpers ((D.history D.targets.length G).take a)).length+
      ((univ.filter fun i=>x i=1).card:ℝ) := by exact_mod_cast match_helper_count a _ m
  have e : (D.targets.length:ℝ)=a+k := by exact_mod_cast eq.symm
  exact ⟨ok,by rwa [←count,←e] at ht⟩

end
end EvenDegeneracy.UW.Schedule
