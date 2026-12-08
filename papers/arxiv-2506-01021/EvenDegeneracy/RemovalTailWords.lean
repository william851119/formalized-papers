import EvenDegeneracy.RemovalTailTrace
import EvenDegeneracy.RecordBounds
import EvenDegeneracy.StoppedPrefixes

namespace EvenDegeneracy.UW
open Finset Random Real Concentration CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ}

/-- The ordered input needed for the stopped-process calculation. -/
structure Schedule (V : Type*) (s : ℕ) where
  blocks : Fin s→Finset V
  positive : 0<s
  targets : List V

namespace Schedule
variable (D : Schedule V s)

def history (t : ℕ) (G : SimpleGraph V) := trace G D.blocks D.positive univ 0 (D.targets.take t)

def next {t : ℕ} (lt : t<D.targets.length) (G : SimpleGraph V) :=
  let tr := D.history t G
  round G D.blocks D.positive (univ\(removed tr).toFinset) (helpers tr).length D.targets[t]

theorem history_succ {t : ℕ} (lt : t<D.targets.length) (G : SimpleGraph V) :
    D.history (t+1) G=if Succeeds (D.history t G) then D.history t G++[D.next lt G] else D.history t G := by
  unfold history next
  rw [List.take_succ_eq_append_getElem lt,trace_snoc]
  simp [history]

theorem history_length {t : ℕ} (ht : t≤D.targets.length) {G : SimpleGraph V} (ok : Succeeds (D.history t G)) :
    (D.history t G).length=t := by
  exact (trace_length_of_success G D.blocks D.positive _ _ _ ok).trans (by simp [ht])

theorem next_matches {a k : ℕ} (lt : a+k<D.targets.length) (G : SimpleGraph V) {x : Fin (k+1)→Bit}
    (m : Matches a (D.history (a+(k+1)) G) x) :
    Matches a (D.history (a+k) G) (fun i=>x i.castSucc) ∧ roundBit (D.next lt G)=x (Fin.last k) := by
  change Matches a (D.history ((a+k)+1) G) x at m
  rw [D.history_succ lt] at m
  by_cases ok : Succeeds (D.history (a+k) G)
  · rw [if_pos ok] at m
    have eq := m.2
    have enough : a≤(D.history (a+k) G).length := by rw [D.history_length lt.le ok]; omega
    rw [List.drop_append_of_le_length enough,List.map_append,List.map_singleton,List.ofFn_succ'] at eq
    have split := List.concat_inj.mp (by simpa only [List.concat_eq_append] using eq)
    exact ⟨⟨ok,split.1⟩,split.2⟩
  · rw [if_neg ok] at m
    exact False.elim (ok m.1)

variable {Z : Type*}
def wordMass (P : Law (SimpleGraph V)) (a k : ℕ) (x : Fin k→Bit) :=
  prob P (fun G=>Matches a (D.history (a+k) G) x)

/-- Sum the conditional parity bounds over the distinct adaptive observations. Only
words completed by a successful run contribute; a failure discards probability mass. -/
theorem word_step (P : Law (SimpleGraph V)) (a k : ℕ) (lt : a+k<D.targets.length)
    (obs : SimpleGraph V→Z) (determines : ∀ G H,obs G=obs H → D.history (a+k) G=D.history (a+k) H)
    {e : ℝ} (pos : 0≤e)
    (unbiased : ∀ G,Succeeds (D.history (a+k) G) → ∀live : 0<prob P (fun H=>obs H=obs G),∀d,
      prob (condition P (fun H=>obs H=obs G) live) (fun H=>roundBit (D.next lt H)=d)≤1/2+e)
    (x : Fin (k+1)→Bit) :
    D.wordMass P a (k+1) x≤(1/2+e)*D.wordMass P a k (fun i=>x i.castSucc) := by
  let C (G : SimpleGraph V) := Matches a (D.history (a+k) G) (fun i=>x i.castSucc)
  let T (G : SimpleGraph V) := roundBit (D.next lt G)=x (Fin.last k)
  calc
    _ ≤ prob P (fun G=>C G ∧ T G) := prob_mono P _ _ (fun G h=>D.next_matches lt G h)
    _ ≤ _ := prob_by_records P obs C T (by linarith) (fun G H eq=>by dsimp [C]; rw [determines G H eq])
      (fun G cg live=>unbiased G cg.1 live _)

theorem prefix_tail_bound (P : Law (SimpleGraph V)) (a n : ℕ) (size : D.targets.length≤n)
    (large : 16≤n) (obs : ℕ→SimpleGraph V→Z)
    (determines : ∀ t G H,obs t G=obs t H → D.history t G=D.history t H)
    {e : ℝ} (pos : 0≤e) (tiny : (n:ℝ)*e≤1)
    (unbiased : ∀ (t : ℕ) (lt : t<D.targets.length), a≤t → ∀ G,Succeeds (D.history t G) →
      ∀live : 0<prob P (fun H=>obs t H=obs t G),∀d,
        prob (condition P (fun H=>obs t H=obs t G) live) (fun H=>roundBit (D.next lt H)=d)≤1/2+e)
    {k : ℕ} (cap : a+k≤D.targets.length) :
    prob P (fun G=>∃x : Fin k→Bit, Matches a (D.history (a+k) G) x ∧
      (n:ℝ)^(3/4:ℝ)≤|deviation x|)≤exp (-(sqrt n)) := by
  have mass := word_mass_bound (D.wordMass P a) k (b:=1/2+e) (by linarith)
    (fun x=>prob_le_one _ _) (fun i hi x=>D.word_step P a i (by omega) _ (determines (a+i)) pos
      (unbiased _ _ (by omega)) x)
  have bad := prob_bad_prefix P (fun G=>readWord a k (D.history (a+k) G)) ((n:ℝ)^(3/4:ℝ))
  simp only [readWord_iff] at bad
  exact bad.trans (prefix_tail_sqrt large (by omega) (D.wordMass P a k) pos tiny (mass k le_rfl))

end Schedule
end
end EvenDegeneracy.UW
