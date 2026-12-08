import BoxDichotomy.CoverBranches

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def trivialCert (X Y : Type*) [Fintype X] [Fintype Y] {R : X→Y→Prop} (h : ∀x y,R x y) (p q : ℕ) :
    Certificate R p q where
  tiles := {(univ,univ)}
  good := by rintro T hm; obtain rfl := mem_singleton.mp hm; exact Or.inl (fun x _ y _=>h x y)
  covers := fun _ _ _=>⟨_,mem_singleton_self _,mem_univ _,mem_univ _⟩

theorem height_cost (n m p q : ℕ) : 2^(height n p)*p*q≤2*weight p q n m := by
  have h := Nat.mul_le_mul_right q (Nat.mul_le_mul_right p (leaves_le n p))
  have prod := Nat.mul_le_mul_right q (Nat.div_mul_le_self n p)
  dsimp only [weight]
  nlinarith only [h,prod,Nat.zero_le (m*p)]

theorem node_weight (e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ) (p q : ℕ) :
    let H := height (Fintype.card X) p
    ∑z : Nodes H, weight p q (pointNode e p z).card (intervalNode a b p z).card ≤
      7*(H+1)*weight p q (Fintype.card X) (Fintype.card Y) := by
  intro H
  have Xs := Nat.mul_le_mul_right q (point_total e p H)
  have Ys := Nat.mul_le_mul_right p (interval_total a b p H)
  have cnt := Nat.mul_le_mul_right q (Nat.mul_le_mul_right p (node_count H))
  have leaves := height_cost (Fintype.card X) (Fintype.card Y) p q
  change 2^H*p*q≤_ at leaves
  simp only [weight,sum_add_distrib,←sum_mul,sum_const,card_univ,nsmul_eq_mul]
  rw [pow_succ] at cnt
  simp only [weight] at leaves
  simp only [Nat.cast_id]
  nlinarith only [Xs,Ys,cnt,leaves,Nat.zero_le (H*(Fintype.card X*q)),
    Nat.zero_le (H*(Fintype.card Y*p)),Nat.zero_le (H*(p*q)),Nat.zero_le (Fintype.card X*q),
    Nat.zero_le (Fintype.card Y*p),Nat.zero_le (p*q)]

/-- In the final coordinate, full blocks terminate immediately, so this step spends no
additional logarithmic factor. -/
theorem last_orientation (R : X→Y→Prop) (pos : X→ℝ) (lo hi : Y→ℝ) (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (all : ∀x y,R x y) :
    ∃D : Certificate (fun x y=> (lo y≤pos x ∧ pos x≤hi y) ∧ R x y) p q,
      D.tiles.card*p*q ≤ 8*weight p q (Fintype.card X) (Fintype.card Y) := by
  obtain ⟨e,a,b,_,interval⟩ := interval_ranks pos lo hi
  let H := height (Fintype.card X) p
  let C (z : Nodes H) := trivialCert (pointNode e p z) (intervalNode a b p z)
    (fun x y=>all x.val y.val) p q
  obtain ⟨D,cap⟩ := branches e a b p q hp hq R H rfl C
  have eq : (fun x y=> (lo y≤pos x ∧ pos x≤hi y) ∧ R x y) =
      (fun x y=> (a y≤(e x).val ∧ (e x).val<b y) ∧ R x y) :=
    funext (fun x=>funext (fun y=>propext (and_congr_left' (interval x y))))
  rw [eq]
  refine ⟨D,cap.trans ?_⟩
  have cnt := Nat.mul_le_mul_right q (Nat.mul_le_mul_right p (node_count H))
  have hc := height_cost (Fintype.card X) (Fintype.card Y) p q
  change 2^H*p*q≤_ at hc
  simp only [C,trivialCert,card_singleton,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [pow_succ] at cnt
  simp only [weight] at *
  nlinarith only [cnt,hc,Nat.zero_le (Fintype.card X*q),Nat.zero_le (p*q)]

/-- Recurse on each complete node and retain the already short pieces unchanged. -/
theorem next_orientation (R : X→Y→Prop) (pos : X→ℝ) (lo hi : Y→ℝ) (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (K : ℕ) (hk : 1≤K)
    (rec : ∀ U : Finset X, ∀ V : Finset Y, ∃ C : Certificate (fun x:U=>fun y:V=>R x.val y.val) p q,
      C.tiles.card*p*q≤K*weight p q U.card V.card) :
    ∃D : Certificate (fun x y=> (lo y≤pos x ∧ pos x≤hi y) ∧ R x y) p q,
      D.tiles.card*p*q ≤ 12*K*(height (Fintype.card X) p+1)*weight p q (Fintype.card X) (Fintype.card Y) := by
  obtain ⟨e,a,b,_,interval⟩ := interval_ranks pos lo hi
  let H := height (Fintype.card X) p
  let C (z : Nodes H) := (rec (pointNode e p z) (intervalNode a b p z)).choose
  obtain ⟨D,cap⟩ := branches e a b p q hp hq R H rfl C
  have eq : (fun x y=> (lo y≤pos x ∧ pos x≤hi y) ∧ R x y) =
      (fun x y=> (a y≤(e x).val ∧ (e x).val<b y) ∧ R x y) :=
    funext (fun x=>funext (fun y=>propext (and_congr_left' (interval x y))))
  rw [eq]
  refine ⟨D,cap.trans ?_⟩
  have sum := sum_le_sum (s:=(univ : Finset (Nodes H))) (fun z _=>(rec (pointNode e p z) (intervalNode a b p z)).choose_spec)
  simp only [←sum_mul,←mul_sum] at sum
  have bulk := sum.trans (Nat.mul_le_mul_left K (node_weight e a b p q))
  have hc := height_cost (Fintype.card X) (Fintype.card Y) p q
  change 2^H*p*q≤_ at hc
  let W := weight p q (Fintype.card X) (Fintype.card Y)
  have bmass : Fintype.card Y*p≤W := by dsimp [W,weight]; omega
  have extra : W≤K*(H+1)*W := Nat.le_mul_of_pos_left W (by positivity)
  change _≤12*K*(H+1)*W
  change (∑z : Nodes H,(C z).tiles.card)*p*q≤K*(7*(H+1)*W) at bulk
  change 2^H*p*q≤2*W at hc
  nlinarith only [bulk,hc,bmass,extra]

end
end BoxDichotomy.Cover
