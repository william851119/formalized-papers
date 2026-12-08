import BrownErdosSos.NibbleDamping
import BrownErdosSos.NibbleRate

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X]

/-- Cap every acceptance probability at the same prescribed increment.
Only the new damping coins change, after the probability of eligibility is known. -/
theorem equalized_run (H : Factors X I) {h k C D T : ℕ} {δ : ℝ}
    (bounds : DegreeBounds H h k C D) (sep : H.separated T) (large : 4≤D) (hT : T^2≤D)
    (δ0 : 0<δ) (δ1 : δ<1) (time : 0<T)
    (enough : (1-δ)/(T:ℝ) ≤ increment δ h k C) :
    ∃ Ω : Coins X, ∀x∈H.edges,Ω.Pr (fun w=>x∈roll H w T)=(1-δ)/D := by
  let step := (1-δ)/((T:ℝ)*D)
  let bid := δ/(8*D:ℝ)
  have dt : (0:ℝ)<T := by exact_mod_cast time
  have dd : (4:ℝ)≤D := by exact_mod_cast large
  have dp : (0:ℝ)<D := by linarith
  have bid0 : 0≤bid := by dsimp [bid]; positivity
  have bid1 : bid≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have st : 0 < step := div_pos (sub_pos.mpr δ1) (mul_pos dt dp)
  have limit : (T:ℝ)*step=(1-δ)/D := by dsimp [step]; field_simp
  have small : step ≤ increment δ h k C/D := by
    dsimp [step]; rw [←div_div]; exact div_le_div_of_nonneg_right enough dp.le
  have run (q : ℕ) (tq : q≤T) : ∃ Ω : Coins X,Ω.horizon=T ∧ Ω.bid=bid ∧
      ∀x∈H.edges,Ω.Pr (fun w=>x∈roll H w q)=q*step := by
    induction q with
    | zero =>
      let Ω : Coins X := ⟨T,fun _=>bid,fun _=>⟨bid0,bid1⟩,bid,fun _ _=>rfl⟩
      refine ⟨Ω,rfl,rfl,fun x _=>?_⟩
      simp [roll,Factors.run,Coins.Pr,prob]
    | succ q ih =>
      obtain ⟨Ω,hor,bids,prev⟩ := ih (by omega)
      have before : q<Ω.horizon := by omega
      have past (x : X) (hx : x∈H.edges) : Ω.Pr (fun w=>x∈roll H w q)≤(1-δ)/D := by
        rw [prev x hx,←limit]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show q≤T by omega)) st.le
      let P (x : X) := Ω.Pr (opportunity H q x)
      have ok (x : X) (hx : x∈H.edges) : step≤P x :=
        small.trans (opportunity_rate H Ω bounds sep large hT δ0 δ1.le before (by omega) bids past hx)
      let f (x : X) := if x∈H.edges then step/P x else 0
      have valid (x : X) : 0≤f x ∧ f x≤1 := by
        by_cases hx : x∈H.edges
        · have ppos := st.trans_le (ok x hx)
          simp only [f,if_pos hx]
          exact ⟨div_nonneg st.le ppos.le,(div_le_one ppos).mpr (ok x hx)⟩
        · simp [f,hx]
      let Ω' := Ω.adjust q f valid
      refine ⟨Ω',hor,bids,fun x hx=>?_⟩
      have prev' := Ω.adjust_prob before f valid _ (old_reads H q x)
      have same := Ω.adjust_prob before f valid _ (opportunity_reads H q x)
      have rate : Ω'.rate (q,true,x)=step/P x := by simp [Ω',Coins.adjust,f,hx]
      rw [damped_step H Ω' before,prev',prev x hx,same,rate]
      change q*step+P x*(step/P x)=(↑(q+1):ℝ)*step
      rw [show P x*(step/P x)=step by field_simp [(st.trans_le (ok x hx)).ne']]
      push_cast; ring
  obtain ⟨Ω,_,_,done⟩ := run T le_rfl
  exact ⟨Ω,fun x hx=>(done x hx).trans limit⟩

end
end BrownErdosSos.Nibble
