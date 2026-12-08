import EvenDegeneracy.GeneralInput
import EvenDegeneracy.RemovalTailTransfer
import EvenDegeneracy.RemovalTailProbability
import EvenDegeneracy.FlexibleRound

namespace EvenDegeneracy.UW.Input
open Finset Random Real Asymptotics CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s n : ℕ} (I : Input V s)

theorem within_probability {b r p : ℝ} (hp : 0≤p) (hq : p≤1) (size : Fintype.card V=n)
    (large : 16≤n) (bal : I.Balanced)
    (space : (I.a.length:ℝ)+I.u.length/2+(n:ℝ)^(3/4:ℝ)≤n/3)
    (grid : r*(n:ℝ)^b≤((min (min s (I.bin 0).card) ((I.bin 0).card.choose 2):ℕ):ℝ))
    (block : ∀N : ℕ,(N:ℝ)≤n/3 → r*(n:ℝ)^b≤((I.W.card/(s+1)-N/s:ℕ):ℝ))
    (bias : 32*(n:ℝ)*flexibleBias b r (pStar p) n≤1)
    (info : SimpleGraph I.A × (↥I.A→Bit) × Bit)
    (init : 0<prob (graphLaw V p hp hq) (fun H=>revealed I.A H=info)) :
    1-((n:ℝ)+1)*(exp (-(sqrt n))+4*exp (-(p*r/2*(n:ℝ)^b)))≤
      prob (partiallyRevealed p hp hq I.A info init) (I.schedule.Within I.a.length ((n:ℝ)^(3/4:ℝ))) := by
  let δ := flexibleBias b r (pStar p) n
  have nn : 0≤δ := by dsimp [δ,flexibleBias]; positivity
  have one : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have length : I.schedule.targets.length=I.a.length+I.u.length := List.length_append
  have total := I.total; rw [size] at total
  apply I.schedule.single_run _ (by omega) (by omega) large I.snapshot
    (fun _ _ _ h=>congrArg Prod.fst h) (e:=2*δ) (cap:=(n:ℝ)/3) (by positivity)
    (by change 32*(n:ℝ)*δ≤1 at bias; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) nn])
    (by positivity) (by simpa only [length,Nat.add_sub_cancel_left] using space)
  · intro t lt afterA G ok live d
    let F := I.makePrefix t G ok
    obtain ⟨covers,aP,disj⟩ := I.principal_set t
    apply F.transfer_pivot I.schedule lt I.A (I.principals t) covers aP hp hq info init
      (fun H=>I.snapshot t H=I.snapshot t G) rfl live (fun _ h=>congrArg Prod.fst h) d
    intro initial pos
    exact F.pivot_bound_of_scale I.A (I.principals t) hp hq size one (by rw [Grid.eta_eq]; exact grid)
      bias covers aP disj _ (I.fresh_U lt afterA) (I.target_off lt) initial pos d
  · intro t lt G ok used live
    let F := I.makePrefix t G ok
    obtain ⟨covers,aP,disj⟩ := I.principal_set t
    apply F.transfer_fail I.schedule lt I.A (I.principals t) covers aP hp hq info init
      (fun H=>I.snapshot t H=I.snapshot t G) rfl live (fun _ h=>congrArg Prod.fst h) rfl
    intro initial pos
    apply F.fail_bound_of_scale I.A (I.principals t) hp hq size one (by rw [Grid.eta_eq]; exact grid)
      bias covers aP disj _ (I.target_off lt) (I.next_live lt G ok) _ initial pos
    rw [Prefix.current,F.current_card]
    exact (block F.order.length used).trans (Nat.cast_le.mpr (Nat.sub_le_sub_right (I.lower_bin bal _) _))

/-- The successful output of Definition 4.1 and its actual remaining size. -/
def Output (I : Input V s) (n : ℕ) (error : ℝ) (G : SimpleGraph V) :=
  let tr := trace G I.schedule.blocks I.hs univ 0 I.targets
  let kept := univ \ (removed tr).toFinset
  Succeeds tr ∧ kept⊆I.W ∧ Deletes G univ (removed tr) kept ∧ |(kept.card:ℝ)-(n:ℝ)/4|≤error

theorem within_output (size : Fintype.card V=n) (G : SimpleGraph V) {T : ℝ}
    (within : I.schedule.Within I.a.length T G) :
    I.Output n (T+I.a.length+2*|(I.W.card:ℝ)-(n:ℝ)/2|) G := by
  have ok := within.1
  let F := I.makePrefix I.targets.length G (by simpa only [schedule] using ok)
  have tgt : F.targets=I.targets := List.take_length
  have tr : F.tr=trace G I.schedule.blocks I.hs univ 0 I.targets := by
    change trace _ _ _ _ _ (I.targets.take I.targets.length)=_
    rw [List.take_length]
    rfl
  have active : ∀v∈F.targets,v∈(univ : Finset V) := by simp
  have parts : ∀v∈F.targets,∀j,v∉F.B j := fun u hu j h=>F.outside u hu ((F.partition j u).mp h).1
  obtain ⟨left,legal,off⟩ := trace_correct _ _ _ _ _ _ F.nd active parts F.success
  have rem : left=F.left := Deletes.remainder legal
  subst left
  have total := I.total; rw [size] at total
  have subset : F.left⊆I.W := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun h=>off v (tgt.symm ▸ List.mem_toFinset.mp h) hv⟩
  have removed_le : F.order.length≤I.W.card := by
    let f : Fin F.order.length ↪ I.W := ⟨fun j=>⟨F.order.get j,(F.cyclic j).1⟩,
      fun _ _ h=>List.nodup_iff_injective_get.mp F.order_nodup (congrArg Subtype.val h)⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have retained : F.left.card=I.W.card-F.order.length := by
    rw [F.left_card,size,tgt,targets,List.length_append]; omega
  have tail : |(F.order.length:ℝ)-((I.a.length:ℝ)+I.u.length)/2|≤T+I.a.length/2 := by
    have length : I.schedule.targets.length=I.a.length+I.u.length := List.length_append
    change |((helpers (I.schedule.history I.schedule.targets.length G)).length:ℝ)-_|≤_
    simpa only [length,Nat.cast_add] using within.2
  have output := (flexible_window total removed_le tail).2
  change Succeeds _ ∧ _ ∧ _ ∧ _
  rw [←tr]
  refine ⟨F.success,subset,legal,?_⟩
  change |(F.left.card:ℝ)-(n:ℝ)/4|≤_
  simpa only [←retained] using output

end
end EvenDegeneracy.UW.Input
