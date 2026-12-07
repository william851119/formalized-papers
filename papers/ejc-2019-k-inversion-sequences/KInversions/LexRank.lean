import KInversions.LexBlocks
import Mathlib.Data.Finset.Sort

namespace KInversions
open Finset
variable {n k : ℕ}

/-- A mixed-radix integer encoding of the paper's lexicographic order
on a color and a permutation value. -/
def lexKey (c : Fin n → Fin k) (x : Fin n) := (c x).val*n+x.val

private theorem key_band (c : Fin n → Fin k) (x y : Fin n) (h : c x<c y) :
    lexKey c x<lexKey c y := by
  calc _ < (c x).val*n+n := Nat.add_lt_add_left x.isLt _
       _ = ((c x).val+1)*n := (Nat.succ_mul _ _).symm
       _ ≤ (c y).val*n := Nat.mul_le_mul_right n h
       _ ≤ _ := Nat.le_add_right _ _

theorem lexKey_lt (c : Fin n → Fin k) (x y : Fin n) :
    lexKey c x<lexKey c y ↔ LexAsc (c x).val x.val (c y).val y.val := by
  rcases lt_trichotomy (c x) (c y) with lt|eq|gt
  · exact iff_of_true (key_band c x y lt) (Or.inl lt)
  · simp [lexKey,LexAsc,eq]
  · have h := key_band c y x gt
    have : (c y).val<(c x).val := gt
    unfold LexAsc
    omega

theorem lexKey_injective (c : Fin n → Fin k) : Function.Injective (lexKey c) := by
  intro x y eq
  have e := congrArg (·%n) eq
  simp only [lexKey,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at e
  exact Fin.ext e

/-- Ranking the keys in S and reading the values of S at those ranks is the
increasing bijection φ for this block. -/
noncomputable def rankBlock (c : Fin n → Fin k) (S : Finset (Fin n)) : Equiv.Perm S := by
  let U := S.image (lexKey c)
  have card : U.card=S.card := card_image_of_injective _ (lexKey_injective c)
  let f (x : S) : U := ⟨lexKey c x,mem_image_of_mem _ x.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext ((lexKey_injective c) (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ⟨⟨x,hx⟩,rfl⟩
  exact (Equiv.ofBijective f bij).trans ((U.orderIsoOfFin card).symm.toEquiv.trans
    (S.orderIsoOfFin rfl).toEquiv)

theorem rankBlock_lt (c : Fin n → Fin k) (S : Finset (Fin n)) (x y : S) :
    (rankBlock c S x).val < (rankBlock c S y).val ↔ lexKey c x<lexKey c y := by
  let U := S.image (lexKey c)
  have card : U.card=S.card := card_image_of_injective _ (lexKey_injective c)
  let key (a : S) : U := ⟨lexKey c a,mem_image_of_mem _ a.property⟩
  change (S.orderIsoOfFin rfl) ((U.orderIsoOfFin card).symm (key x)) <
    (S.orderIsoOfFin rfl) ((U.orderIsoOfFin card).symm (key y)) ↔ _
  rw [OrderIso.lt_iff_lt,OrderIso.lt_iff_lt]
  rfl

def blockValues (g : Fin n → Fin n) (a : Fin n) : Finset (Fin n) := univ.filter (fun x => g x=a)

@[simp] theorem mem_blockValues {g : Fin n → Fin n} {a x : Fin n} : x∈blockValues g a ↔ g x=a := by
  simp [blockValues]

private def act (g : Fin n → Fin n) (e : ∀ a, Equiv.Perm (blockValues g a)) (x : Fin n) : Fin n :=
  (e (g x) ⟨x,mem_blockValues.mpr rfl⟩).val

private theorem act_at (g : Fin n → Fin n) (e : ∀ a, Equiv.Perm (blockValues g a))
    (x a : Fin n) (h : g x=a) :
    act g e x=(e a ⟨x,mem_blockValues.mpr h⟩).val := by subst a; rfl

private theorem act_fiber (g : Fin n → Fin n) (e : ∀ a, Equiv.Perm (blockValues g a))
    (x : Fin n) : g (act g e x)=g x :=
  mem_blockValues.mp (e (g x) ⟨x,mem_blockValues.mpr rfl⟩).property

/-- Apply the increasing key-rank bijection independently in every block. -/
noncomputable def blockRank (g : Fin n → Fin n) (c : Fin n → Fin k) : Equiv.Perm (Fin n) where
  toFun := act g (fun a => rankBlock c (blockValues g a))
  invFun := act g (fun a => (rankBlock c (blockValues g a)).symm)
  left_inv x := by
    rw [act_at _ _ _ _ (act_fiber _ _ x)]
    exact congrArg Subtype.val ((rankBlock c (blockValues g (g x))).symm_apply_apply
      (⟨x,mem_blockValues.mpr rfl⟩ : blockValues g (g x)))
  right_inv x := by
    rw [act_at _ _ _ _ (act_fiber _ _ x)]
    exact congrArg Subtype.val ((rankBlock c (blockValues g (g x))).apply_symm_apply
      (⟨x,mem_blockValues.mpr rfl⟩ : blockValues g (g x)))

theorem blockRank_fiber (g : Fin n → Fin n) (c : Fin n → Fin k) (x : Fin n) :
    g (blockRank g c x)=g x := act_fiber g (fun a => rankBlock c (blockValues g a)) x

theorem blockRank_lt (g : Fin n → Fin n) (c : Fin n → Fin k) (x y : Fin n) (same : g x=g y) :
    blockRank g c x < blockRank g c y ↔ LexAsc (c x).val x.val (c y).val y.val := by
  change act g _ x < act g _ y ↔ _
  rw [act_at _ _ _ _ same,act_at _ _ y _ rfl,rankBlock_lt,lexKey_lt]

theorem blockRank_first (B : BlockPerm n k) (i : Fin n) :
    blockRank (headOfValue B.perm) B.color (blockHead B.perm i)=blockHead B.perm i := by
  let g := headOfValue B.perm
  let e := blockRank g B.color
  let a := blockHead B.perm i
  have self : g a=a := blockHead_is_head _ _
  have fiber (x) : g (e x)=g x := blockRank_fiber _ _ x
  have lower (x : Fin n) (hx : g x=a) : a≤x := hx.symm.le.trans (headOfValue_le _ x)
  have least : ∀ x, g x=a → a≤e x := fun x hx => lower (e x) ((fiber x).trans hx)
  have inv : g (e.symm a)=a := (fiber (e.symm a)).symm.trans (by rw [e.apply_symm_apply,self])
  apply le_antisymm _ (least a self)
  by_contra! lt
  have before : a<e.symm a := lt_of_le_of_ne (lower _ inv) (by
    intro eq
    have fix : e a=a := (congrArg e eq).trans (e.apply_symm_apply _)
    exact lt.ne fix.symm)
  have positive := blockHead_color B i
  change (B.color a).val=0 at positive
  have order : LexAsc (B.color a).val a.val (B.color (e.symm a)).val (e.symm a).val := by
    unfold LexAsc
    rcases Nat.eq_zero_or_pos (B.color (e.symm a)).val with zero|pos
    · exact Or.inr ⟨positive.trans zero.symm,before⟩
    · exact Or.inl (positive.trans_lt pos)
  have ill : e a<e (e.symm a) := (blockRank_lt g B.color a (e.symm a) (self.trans inv.symm)).mpr order
  rw [e.apply_symm_apply] at ill
  exact lt_asymm ill lt

end KInversions
