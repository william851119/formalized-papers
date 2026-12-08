import NearlyEven.TerminalQueries
import EvenDegeneracy.Random.Events

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def StoppedAt (S : Finset V) (b : Labels V) (k : ℕ) :=
  pivot S b k=none ∧ ∀i : Fin k,pivot S b i.val≠none

omit [Fintype V] in
theorem stop_of_survivor {S : Finset V} {b : Labels V} {x : V} (hx : x∈remaining S b) :
    ∃k : Fin S.card,StoppedAt S b k.val ∧ x∈S\state S b k.val := by
  have e : ∃n,pivot S b n=none := ⟨S.card,reach_stop S b S.card le_rfl⟩
  let k := Nat.find e
  have stop : pivot S b k=none := Nat.find_spec e
  have early (j : ℕ) (lt : j<k) : pivot S b j≠none := Nat.find_min e lt
  have le : k≤S.card := Nat.find_min' e (reach_stop S b S.card le_rfl)
  have size (j : ℕ) (hj : j≤k) : (state S b j).card=j := by
    induction j with
    | zero=>simp [state]
    | succ j ih=>
      obtain ⟨v,eq⟩ := Option.ne_none_iff_exists'.mp (early j (by omega))
      rw [state_step,eq,card_insert_of_notMem (mem_sdiff.mp ((choice_some ..).mp eq).1).2,ih (by omega)]
  have st : state S b S.card=state S b k := by
    simpa only [Nat.add_sub_of_le le] using stationary stop (S.card-k)
  change x∈S\state S b S.card at hx
  rw [st] at hx
  have lt : (state S b k).card<S.card := card_lt_card ((state_sub S b k).ssubset_of_not_subset (fun hs=>
    (mem_sdiff.mp hx).2 (hs (mem_sdiff.mp hx).1)))
  exact ⟨⟨k,by simpa [size k le_rfl] using lt⟩,⟨stop,fun i=>early _ i.isLt⟩,hx⟩

theorem stopped_bound (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1)
    {q : ℝ} (hq : q≤1) (S A : Finset V) (rates : RandomPart θ A q) (inc : A⊆S)
    (x : V) (before : ∀a∈A,x<a) (k : ℕ) :
    prob (bitPi θ lo hi) (fun u=>StoppedAt S (tapeLabels u) k ∧ x∈S\state S (tapeLabels u) k)≤
      (1-q)^A.card := by
  let D := bitPi θ lo hi
  let E (u : Tape V) := StoppedAt S (tapeLabels u) k ∧ x∈S\state S (tapeLabels u) k
  let S' := S\{x}
  let key (u : Tape V) := transcript S' (tapeLabels u) k
  let c := 1-q
  have cn : 0≤c := sub_nonneg.mpr hq
  apply sum_cells D key E
  intro L
  let T := past L k
  let Y := A∩T
  let Z := A\T
  let hit (u : Tape V) := key u=L ∧ E u
  let pr (u : Tape V) := Prefix S' (tapeLabels u) L
  let mid (u : Tape V) := pr u ∧ endChecks L Z u
  change prob D hit≤c^_ * prob D (fun u=>key u=L)
  have prEq : (fun u=>key u=L)=pr := funext (fun _=>propext (prefix_iff L).symm)
  rw [prEq]
  by_cases ex : ∃u,hit u
  case neg=>exact empty_bound D hit ex (mul_nonneg (pow_nonneg cn _) (prob_nonneg ..))
  have xa : x∉A := fun h=>lt_irrefl x (before x h)
  have dis : Disjoint ({x}:Finset V) Y := disjoint_left.mpr (fun _ m hy=>
    xa (mem_singleton.mp m ▸ (mem_inter.mp hy).1))
  have subY : Y⊆T := inter_subset_right
  have order : ∀v∈({x}:Finset V),∀a∈Y,v<a := fun v m a h=>mem_singleton.mp m ▸ before a (mem_inter.mp h).1
  have data (u : Tape V) (h : hit u) :
      (∀i,∃a,L i=some a) ∧ Disjoint ({x}:Finset V) T ∧ Checked L {x} Y u ∧ mid u := by
    let F := transcript S (tapeLabels u) k
    have src : Prefix S (tapeLabels u) F := (prefix_iff ..).mpr rfl
    have st := prefix_state src (le_refl k)
    obtain ⟨keyL,⟨stop,live⟩,inside⟩ := h
    rw [st] at inside
    have off : Disjoint ({x}:Finset V) (past F k) := by simpa using (mem_sdiff.mp inside).2
    have id : F=L := ((prefix_iff F).mp (prefix_shrink src off)).symm.trans keyL
    have full : Prefix S (tapeLabels u) L := id ▸ src
    have eq : state S (tapeLabels u) k=T := prefix_state full le_rfl
    have xoff : Disjoint ({x}:Finset V) T := by simpa only [T,←id] using off
    have kept : ({x}:Finset V)⊆S\T := singleton_subset_iff.mpr (by simpa only [T,←id] using inside)
    have endRound : choice S (tapeLabels u) T=none := by rw [←eq];exact stop
    refine ⟨fun i=>Option.ne_none_iff_exists'.mp (by rw [←id];exact live i),xoff,
      checks_of_run full endRound kept order,(prefix_iff L).mpr keyL,?_⟩
    intro z hz
    exact (choice_none ..).mp endRound z (mem_sdiff.mpr ⟨inc (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩)
  obtain ⟨u₀,hu⟩ := ex
  obtain ⟨live,off,_,_⟩ := data u₀ hu
  have midFixed (u v : Tape V) (agree : AgreeOff (bundle {x} Y) u v) (m : mid u) : mid v := by
    have ds : Disjoint ({x}:Finset V) S' := disjoint_left.mpr (fun a ha h=>(mem_sdiff.mp h).2 ha)
    refine ⟨prefix_off dis ds agree m.1,?_⟩
    intro z hz
    have zx : z∉({x}:Finset V) := fun eq=>xa (mem_singleton.mp eq ▸ (mem_sdiff.mp hz).1)
    have eq : tapeLabels u T z=tapeLabels v T z := tape_congr dis agree (fun b hb=>by
      have bx : b∉({x}:Finset V) := fun w=>disjoint_left.mp off w hb
      tauto)
    exact eq.symm.trans (m.2 z hz)
  have first := fiber_bound θ lo hi (bundle {x} Y) (mass_bundle rates dis (inter_subset_left (s₂:=T)))
    mid hit (fun u h=>(data u h).2.2.2) midFixed (fun u v a h g=>
      checkpoints_unique subY off a (data u h).2.2.1 (data v g).2.2.1)
  have offZ : Disjoint Z T := disjoint_left.mpr (fun z hz=>(mem_sdiff.mp hz).2)
  have last := terminal_cost θ lo hi hq rates (sdiff_subset (t:=T)) L live offZ (S:=S')
  change prob D mid≤c^Z.card*prob D pr at last
  have total : Y.card+Z.card=A.card := by
    rw [Nat.add_comm]; exact card_sdiff_add_card_inter A T
  calc
    _ ≤ c^Y.card*prob D mid := by simpa [bundle_card dis,c] using first
    _ ≤ c^Y.card*(c^Z.card*prob D pr) := mul_le_mul_of_nonneg_left last (pow_nonneg cn _)
    _ = _ := by rw [←mul_assoc,←pow_add,total]

theorem claim2_6 (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1)
    {q : ℝ} (hq : q≤1) (S A : Finset V) (rates : RandomPart θ A q) (inc : A⊆S)
    (x : V) (before : ∀a∈A,x<a) :
    prob (bitPi θ lo hi) (fun u=>x∈remaining S (tapeLabels u))≤(S.card:ℝ)*(1-q)^A.card := by
  let D := bitPi θ lo hi
  let E (k : Fin S.card) (u : Tape V) := StoppedAt S (tapeLabels u) k.val ∧ x∈S\state S (tapeLabels u) k.val
  have cover := prob_mono D (fun u=>x∈remaining S (tapeLabels u)) (fun u=>∃k,E k u) (fun _ hx=>stop_of_survivor hx)
  refine (cover.trans (prob_union_le D E)).trans ?_
  calc
    _ ≤ ∑ _k : Fin S.card,(1-q)^A.card := sum_le_sum (fun k _=>stopped_bound θ lo hi hq S A rates inc x before k.val)
    _ = _ := by simp

end
end NearlyEven.Scan
