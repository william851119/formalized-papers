import ConvexHoles.ChartHole.HeightTree
import Mathlib.Data.Nat.Find

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def prefixAgree (a x : BinaryWord m) (k : ℕ) : Prop :=
  x.val / 2^(m-k) = a.val / 2^(m-k)

def commonLen (a x : BinaryWord m) : ℕ := Nat.findGreatest (prefixAgree a x) m

def wordRank (a x : BinaryWord m) : ℕ := m - commonLen a x

def onSide (b : Bool) (a x : BinaryWord m) : Prop := if b then a<x else x<a

theorem commonLen_le (a x : BinaryWord m) : commonLen a x ≤ m :=
  Nat.findGreatest_le ..

theorem prefixAgree_at {a x : BinaryWord m} : prefixAgree a x (commonLen a x) :=
  Nat.findGreatest_spec (Nat.zero_le _) (by simp [prefixAgree,Nat.div_eq_of_lt x.isLt,Nat.div_eq_of_lt a.isLt])

theorem matches_common {a x : BinaryWord m} :
    (Prefix.ofWord (commonLen a x) (commonLen_le a x) a).Matches x :=
  ⟨commonLen_le _ _, prefixAgree_at⟩

theorem prefixAgree_mono {a x : BinaryWord m} {j k : ℕ}
    (hj : j≤k) (hk : k≤m) (h : prefixAgree a x k) : prefixAgree a x j := by
  change x.val / 2^(m-j) = a.val / 2^(m-j)
  rw [show m-j=m-k+(k-j) by omega,pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  exact congrArg (· / 2^(k-j)) h

private theorem match_longer_child {a x : BinaryWord m} {p : Prefix} {b : Bool}
    (ha : (p.child b).Matches a) (h : p.len<commonLen a x) :
    (p.child b).Matches x := by
  have short : p.len+1≤commonLen a x := by omega
  exact ⟨ha.1, (prefixAgree_mono short (commonLen_le _ _) prefixAgree_at).trans ha.2⟩

theorem wordLayerSplit (b : Bool) {a v : BinaryWord m} (hv : onSide b a v) :
    ∃ p : Prefix, (p.child (!b)).Matches a ∧ (p.child b).Matches v ∧
      (∀ u, onSide b a u → wordRank a u < wordRank a v → (p.child (!b)).Matches u) ∧
      (∀ u, onSide b a u → wordRank a u = wordRank a v → (p.child b).Matches u) := by
  let p := Prefix.ofWord (commonLen a v) (commonLen_le _ _) a
  have lp : p.len = commonLen a v := rfl
  have pa : p.Matches a := Prefix.matches_ofWord ..
  have pv : p.Matches v := matches_common
  have short : p.len<m := by
    by_contra! nn
    have e : p.len=m := by have := pa.1; omega
    have eq := pv.2.trans pa.2.symm
    rw [e,Nat.sub_self,pow_zero,Nat.div_one,Nat.div_one] at eq
    have same : v=a := Fin.ext eq
    subst v
    cases b <;> simp [onSide] at hv
  have split (u : BinaryWord m) (hu : onSide b a u) (eq : commonLen a u=p.len) :
      (p.child (!b)).Matches a ∧ (p.child b).Matches u := by
    have pu : p.Matches u := ⟨pa.1,eq ▸ (show prefixAgree a u (commonLen a u) from prefixAgree_at) |>.trans pa.2⟩
    have diff (c : Bool) (aa : (p.child c).Matches a) (uu : (p.child c).Matches u) : False := by
      have agr : prefixAgree a u (p.len+1) := uu.2.trans aa.2.symm
      have bd : p.len+1 ≤ commonLen a u := Nat.le_findGreatest (by omega) agr
      omega
    obtain al|ah := Prefix.child_cases pa short <;> obtain ul|uh := Prefix.child_cases pu short
    · exact (diff _ al ul).elim
    · cases b
      · exact ((tree_lo_lt_hi al uh).not_gt hu).elim
      · exact ⟨al,uh⟩
    · cases b
      · exact ⟨ah,ul⟩
      · exact ((tree_lo_lt_hi ul ah).not_gt hu).elim
    · exact (diff _ ah uh).elim
  obtain ⟨ha,hv'⟩ := split v hv lp.symm
  refine ⟨p,ha,hv',?_,?_⟩
  · intro u _ rank
    exact match_longer_child ha (by
      unfold wordRank at rank
      have := commonLen_le a u
      have := commonLen_le a v
      omega)
  · intro u h r
    apply (split u h ?_).2
    unfold wordRank at r
    have := commonLen_le a u
    have := commonLen_le a v
    omega

end
end ConvexHoles
