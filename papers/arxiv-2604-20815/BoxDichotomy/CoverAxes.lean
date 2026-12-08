import BoxDichotomy.CoverOrientation

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section

def sizeFactor (s H : ℕ) := 32^s*(H+1)^(s-1)

private theorem orientation {X Y : Type*} [Fintype X] [Fintype Y] (R : X→Y→Prop)
    (pos : X→ℝ) (lo hi : Y→ℝ) {p q s H : ℕ} (hp : 0<p) (hq : 0<q)
    (heightBound : height (Fintype.card X) p≤H) (base : s=0→∀x y,R x y)
    (rec : ∀ U : Finset X, ∀ V : Finset Y, ∃ C : Certificate (fun x:U=>fun y:V=>R x.val y.val) p q,
      C.tiles.card*p*q≤sizeFactor s H*weight p q U.card V.card) :
    ∃D : Certificate (fun x y=> (lo y≤pos x ∧ pos x≤hi y) ∧ R x y) p q,
      D.tiles.card*p*q≤16*32^s*(H+1)^s*weight p q (Fintype.card X) (Fintype.card Y) := by
  cases s with
  | zero =>
    obtain ⟨D,cap⟩ := last_orientation R pos lo hi p q hp hq (base rfl)
    exact ⟨D,cap.trans (by simp; gcongr; norm_num)⟩
  | succ s =>
    have K : 0<sizeFactor (s+1) H := by unfold sizeFactor; positivity
    obtain ⟨D,cap⟩ := next_orientation R pos lo hi p q hp hq _ K rec
    refine ⟨D,cap.trans ?_⟩
    unfold sizeFactor
    simp only [Nat.add_one_sub_one]
    rw [pow_succ (H+1) s]
    calc _ ≤ 16*(32^(s+1)*(H+1)^s)*(H+1)*weight p q (Fintype.card X) (Fintype.card Y) := by gcongr; norm_num
         _ = _ := by ring

def test {D X Y : Type*} (A : X→Box D) (B : Y→Box D) (ds : List D) (x : X) (y : Y) : Prop :=
  ∀i∈ds, (A x).lo i≤(B y).hi i ∧ (B y).lo i≤(A x).hi i

private theorem height_mono {x y : ℕ} (xy : x≤y) (p : ℕ) : height x p≤height y p :=
  Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right (Nat.div_le_div_right xy) 1)) 1

theorem all_axes {D : Type*} (ds : List D) {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X→Box D) (B : Y→Box D) (p q H : ℕ) (hp : 0<p) (hq : 0<q)
    (boundX : height (Fintype.card X) p≤H) (boundY : height (Fintype.card Y) q≤H) :
    ∃ C : Certificate (test A B ds) p q,
      C.tiles.card*p*q ≤ sizeFactor ds.length H * weight p q (Fintype.card X) (Fintype.card Y) := by
  induction ds generalizing X Y with
  | nil =>
    let C := trivialCert X Y (R:=test A B []) (by simp [test]) p q
    refine ⟨C,?_⟩
    simp [C,trivialCert,sizeFactor,weight]
  | cons i ds ih =>
    let R := test A B ds
    have base (zero : ds.length=0) : ∀x y,R x y := by simp [R,List.length_eq_zero_iff.mp zero,test]
    have recurse (U : Finset X) (V : Finset Y) : ∃ C : Certificate (fun x:U=>fun y:V=>R x.val y.val) p q,
        C.tiles.card*p*q ≤ sizeFactor ds.length H * weight p q U.card V.card := by
      have bx : height (Fintype.card U) p≤H := by simpa only [Fintype.card_coe] using (height_mono (card_le_univ U) p).trans boundX
      have by' : height (Fintype.card V) q≤H := by simpa only [Fintype.card_coe] using (height_mono (card_le_univ V) q).trans boundY
      obtain ⟨C,hC⟩ := ih (fun x:U=>A x.val) (fun y:V=>B y.val) bx by'
      exact ⟨C,by simpa only [Fintype.card_coe] using hC⟩
    have rev (V : Finset Y) (U : Finset X) : ∃ C : Certificate (fun y:V=>fun x:U=>R x.val y.val) q p,
        C.tiles.card*q*p ≤ sizeFactor ds.length H * weight q p V.card U.card := by
      obtain ⟨C,cap⟩ := recurse U V
      exact ⟨C.swap,by simpa only [Certificate.swap,card_map,weight,Nat.add_comm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using cap⟩
    obtain ⟨L,cL⟩ := orientation R (fun x=>(A x).lo i) (fun y=>(B y).lo i) (fun y=>(B y).hi i) hp hq boundX base recurse
    obtain ⟨S,cS⟩ := orientation (fun y x=>R x y) (fun y=>(B y).lo i) (fun x=>(A x).lo i) (fun x=>(A x).hi i)
      hq hp boundY (fun zero y x=>base zero x y) rev
    have eq (x : X) (y : Y) : test A B (i::ds) x y ↔
        (((B y).lo i≤(A x).lo i ∧ (A x).lo i≤(B y).hi i) ∧ R x y) ∨
        (((A x).lo i≤(B y).lo i ∧ (B y).lo i≤(A x).hi i) ∧ R x y) := by
      simp only [test,List.mem_cons,forall_eq_or_imp,R]
      rw [overlap_lower ((A x).valid i) ((B y).valid i),or_and_right]
    let C := L.union S.swap eq
    refine ⟨C,?_⟩
    have n : C.tiles.card≤L.tiles.card+S.tiles.card := (card_union_le ..).trans_eq (by simp [Certificate.swap])
    have cnt := Nat.mul_le_mul_right q (Nat.mul_le_mul_right p n)
    rw [Nat.add_mul,Nat.add_mul] at cnt
    have cs : S.tiles.card*p*q ≤ 16*32^ds.length*(H+1)^ds.length*weight p q (Fintype.card X) (Fintype.card Y) := by
      simpa only [weight,Nat.add_comm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using cS
    apply cnt.trans ((Nat.add_le_add cL cs).trans_eq ?_)
    simp only [sizeFactor,List.length_cons,Nat.add_one_sub_one,pow_succ 32]
    ring

end
end BoxDichotomy.Cover
