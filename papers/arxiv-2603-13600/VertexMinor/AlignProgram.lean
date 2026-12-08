import VertexMinor.AlignStep
import EvenDegeneracy.QueryRows

namespace VertexMinor.Bipartite.Align
open Finset Matrix CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {I J U T L R : Type*}

def finish {m : ℕ} (A : Mat (Idx m L) (Idx 0 R)) : Mat (Idx 0 L) R :=
  fun i j=>A (.inr (emptyIdx L i)) (.inr j)

def putBack (t : ℕ) (L R : Type*) : Mat (Idx t (Option L)) R ≃ Mat (Idx (t+1) L) R :=
  Matrix.reindex (rebase t L).symm (Equiv.refl R)

def run : (m t : ℕ) → {L : Type u} → {R : Type v} →
    Mat (Idx m L) (Idx t R) → Option (Mat (Idx t L) R)
  | _,0,_,_,A => some (finish A)
  | 0,_+1,_,_,_ => none
  | m+1,t+1,L,R,A => if A (.inl 0) (.inl 0)=1 then
      Option.map (putBack t L R) (run m t ((successData m t L R A).2.2))
    else run m (t+1) ((failureData m t L R A).2.2)
termination_by m _ => m

def success : ℕ→ℕ→ℝ
  | _,0 => 1
  | 0,_+1 => 0
  | m+1,t+1 => (success m t+success m (t+1))/2

def accepts {X Y : Type*} (f : X→Option Y) (E : Y→Prop) (x : X) := ∃ y,f x=some y ∧ E y

theorem flat_submatrix [Fintype I] [Fintype J] [Fintype U] [Fintype T]
    [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq T] (e : U ↪ I) (f : T ↪ J) :
    push (flatLaw (Mat I J)) (fun A=>A.submatrix e f)=flatLaw (Mat U T) := by
  let c : (I×J→Bit) ≃ Mat I J := Equiv.curry I J Bit
  let d : (U×T→Bit) ≃ Mat U T := Equiv.curry U T Bit
  let proj (z : I×J→Bit) (v : U×T) := z ((e.prodMap f) v)
  change push _ (d ∘ proj ∘ c.symm)=_
  have h₁ := flat_equiv c.symm
  have h₂ : push (flatLaw (I×J→Bit)) proj=flatLaw (U×T→Bit) := by
    rw [flat_iid,flat_iid]
    exact iid_subvector _ _ _ (e.prodMap f)
  have h₃ := flat_equiv d
  rw [←push_comp,←push_comp,h₁,h₂,h₃]

private theorem prob_finish {m : ℕ} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] (E : Mat (Idx 0 L) R→Prop) :
    prob (flatLaw (Mat (Idx m L) (Idx 0 R))) (fun A => E (finish A))=prob (flatLaw _) E := by
  have law := flat_submatrix ((emptyIdx L).toEmbedding.trans (Function.Embedding.inr : L ↪ Idx m L))
    (Function.Embedding.inr : R ↪ Idx 0 R)
  rw [←prob_after_push (flatLaw (Mat (Idx m L) (Idx 0 R))) finish E]
  exact congrArg (fun P=>prob P E) law

/-- Conditioning on any successful history leaves a uniformly random correctly
aligned rectangle. The displayed factor is the exact aggregate success probability. -/
theorem run_prob (m t : ℕ) (L : Type u) (R : Type v) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Mat (Idx t L) R→Prop) :
    prob (flatLaw _) (accepts (run m t (L:=L) (R:=R)) E)=success m t*prob (flatLaw _) E := by
  induction m generalizing t L with
  | zero =>
    cases t with
    | zero =>
      simp only [success,one_mul]
      convert prob_finish (m:=0) E using 1
      congr 1
      funext A
      simp [accepts,run]
    | succ t => simp [run,success,accepts,prob]
  | succ m ih =>
    cases t with
    | zero =>
      simp only [success,one_mul]
      convert prob_finish (m:=m+1) E using 1
      congr 1
      funext A
      simp [accepts,run]
    | succ t =>
      let S := successData m t L R
      let F := failureData m t L R
      let test (A : Mat (Idx (m+1) L) (Idx (t+1) R)) := A (.inl 0) (.inl 0)
      let Es (B : Mat (Idx t (Option L)) R) := E (putBack t L R B)
      let Fs := accepts (run m t (L:=Option L) (R:=R)) Es
      let Ff := accepts (run m (t+1) (L:=L) (R:=R)) E
      let event := accepts (run (m+1) (t+1) (L:=L) (R:=R)) E
      have hs (A) : (test A=1 ∧ event A) ↔ (S A).1=1 ∧ Fs (S A).2.2 := by
        have coin : (S A).1=test A := rfl
        rw [coin,and_congr_right_iff]
        intro pos
        change A (.inl 0) (.inl 0)=1 at pos
        simp [event,run,pos,Fs,accepts,S,Es]
      have hf (A) : (test A=0 ∧ event A) ↔ (F A).1=0 ∧ Ff (F A).2.2 := by
        have coin : (F A).1=test A := rfl
        rw [coin,and_congr_right_iff]
        intro no
        change A (.inl 0) (.inl 0)=0 at no
        simp [event,run,no,Ff,accepts,F]
      have split := prob_split (flatLaw _) test event
      simp_rw [hs,hf] at split
      rw [flat_coin S 1 Fs,flat_coin F 0 Ff] at split
      have left := ih t (Option L) Es
      have right := ih (t+1) L E
      have rel :=flat_prob_equiv (putBack t L R) E
      dsimp only [Fs,Ff] at split
      rw [left,right,rel] at split
      rw [show prob _ (accepts (run (m+1) (t+1) (L:=L) (R:=R)) E)=_ from split,success]
      ring

end
end VertexMinor.Bipartite.Align
