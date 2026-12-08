import EvenDegeneracy.Random.Bits

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section

def toggle {m : ℕ} (i : Fin m) (s : Fin (m+1)→Bit) (j : Fin (m+1)) : Bit :=
  if j=i.castSucc ∨ j=i.succ then s j+1 else s j

theorem bit_twice (b : Bit) : b+1+1=b := by rw [add_assoc,show (1:Bit)+1=0 from rfl,add_zero]

theorem bit_add_one_of_ne (a b : Bit) (h : a≠b) : a+1=b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> first | rfl | contradiction

theorem toggle_involutive {m : ℕ} (i : Fin m) : Function.Involutive (toggle i) := by
  intro s
  funext j
  by_cases h : j=i.castSucc ∨ j=i.succ <;> simp [toggle,h,bit_twice]

theorem toggle_sum {m : ℕ} (i : Fin m) (s : Fin (m+1)→Bit) : ∑j,toggle i s j=∑j,s j := by
  have apart : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have eq (j) : toggle i s j = s j+((if j=i.castSucc then 1 else 0)+(if j=i.succ then 1 else 0)) := by
    by_cases h:j=i.castSucc
    · subst j; simp [toggle,apart]
    · by_cases h':j=i.succ
      · subst j; simp [toggle,apart.symm]
      · simp [toggle,h,h']
  simp only [eq,sum_add_distrib]
  simp [show (1:Bit)+1=0 from rfl]

/-- Adjacent two-bit switches connect every two strings of the same parity. -/
theorem adjacent_invariant {m : ℕ} (f : (Fin (m+1)→Bit)→ℝ)
    (inv : ∀i s,f (toggle i s)=f s) (s t : Fin (m+1)→Bit) (eq : (∑j,s j)=∑j,t j) : f s=f t := by
  induction m with
  | zero =>
    change (∑j : Fin 1,s j)=∑j : Fin 1,t j at eq
    have id : s=t := funext (fun (i : Fin 1)=>by simpa only [Fin.sum_univ_one,Subsingleton.elim i 0] using eq)
    rw [id]
  | succ m ih =>
    let u := if s 0=t 0 then s else toggle (0:Fin (m+1)) s
    have same : u 0=t 0 := by
      by_cases h : s 0=t 0
      · simp [u,h]
      · simpa [u,h,toggle] using bit_add_one_of_ne _ _ h
    have us : f u=f s := by dsimp only [u]; split <;> first | rfl | apply inv
    have sum : (∑j,u j)=∑j,t j := by
      dsimp only [u]
      split <;> first | exact eq | exact (toggle_sum ..).trans eq
    have rest : (∑j : Fin (m+1),u j.succ)=∑j : Fin (m+1),t j.succ := by
      rw [Fin.sum_univ_succ u,Fin.sum_univ_succ t,same] at sum
      exact add_left_cancel sum
    let g (z : Fin (m+1)→Bit) := f (Fin.cons (t 0) z)
    have stay (i : Fin m) (z : Fin (m+1)→Bit) : g (toggle i z)=g z := by
      have id : Fin.cons (t 0) (toggle i z)=toggle i.succ (Fin.cons (t 0) z) := by
        funext j
        refine Fin.cases ?_ (fun b=>?_) j
        · simp [toggle,Fin.ext_iff]
        · simp [toggle,Fin.ext_iff]
      exact (congrArg f id).trans (inv _ _)
    have h := ih g stay (fun j=>u j.succ) (fun j=>t j.succ) rest
    have ueq : Fin.cons (t 0) (fun j=>u j.succ)=u := by rw [←same]; exact Fin.cons_self_tail _
    have teq : Fin.cons (t 0) (fun j=>t j.succ)=t := Fin.cons_self_tail _
    exact us.symm.trans (by simpa only [g,ueq,teq] using h)

theorem fixed_of_adjacent {m : ℕ} (P : Law (Fin (m+1)→Bit)) (b : Bit)
    (off : ∀s,(∑i,s i)≠b → P.mass s=0) (inv : ∀i s,P.mass (toggle i s)=P.mass s) :
    FixedParity P b := by
  intro s
  by_cases hs : (∑i,s i)=b
  · rw [if_pos hs,Fintype.card_fin,pow_succ]
    let e := (Fin.consEquiv (fun _ : Fin (m+1)=>Bit))
    have total := P.total
    rw [←e.sum_comp P.mass,Fintype.sum_prod_type,sum_comm] at total
    have layer (z : Fin m→Bit) : (∑a,P.mass (Fin.cons a z)) = P.mass s := by
      let a := b-∑j,z j
      have eq (c : Bit) : (∑i,Fin.cons c z i)=b ↔ c=a := by
        simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
        exact eq_sub_iff_add_eq.symm
      rw [sum_eq_single a]
      · exact adjacent_invariant _ inv _ _ (((eq a).mpr rfl).trans hs.symm)
      · intro c _ hc; exact off _ (fun h=>hc ((eq c).mp h))
      · simp
    change (∑z : Fin m→Bit,∑a,P.mass (Fin.cons a z))=1 at total
    simp only [layer,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at total
    apply (eq_div_iff (by positivity)).mpr
    linarith
  · rw [if_neg hs,off s hs]

end
end EvenDegeneracy.Random
