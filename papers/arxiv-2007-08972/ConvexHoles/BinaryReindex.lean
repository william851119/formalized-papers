import ConvexHoles.BinaryNet
import AlmostNets.Coarse
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Logic.Equiv.Fin.Basic

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The coordinate cell of an actual point, using the terminating expansion
at a dyadic endpoint. -/
def dyadicBin (n : ℕ) (x : ℝ) (mem : x∈Set.Ico (0:ℝ) 1) : BinaryWord n :=
  ⟨⌊x*(2:ℝ)^n⌋₊,by
    apply (Nat.floor_lt (mul_nonneg mem.1 (by positivity))).2
    push_cast
    simpa using mul_lt_mul_of_pos_right mem.2 (by positivity : 0<(2:ℝ)^n)⟩

theorem dyadicBin_prefix {k n : ℕ} (fit : k≤n) (x : ℝ) (mem : x∈Set.Ico (0:ℝ) 1) :
    (dyadicBin n x mem).val / 2^(n-k) = (dyadicBin k x mem).val := by
  change ⌊x*(2:ℝ)^n⌋₊ / 2^(n-k) = ⌊x*(2:ℝ)^k⌋₊
  rw [← Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [div_eq_iff (by positivity : ((2:ℝ)^(n-k))≠0),mul_assoc,← pow_add,Nat.add_sub_of_le fit]

def prefixBox {d : ℕ} (a : Fin d → Prefix) : AlmostNets.BasicBox 2 d :=
  ⟨fun i => (a i).len,fun i => (a i).addr⟩

theorem mem_prefixBox {d : ℕ} (a : Fin d → Prefix) (x : AlmostNets.Point d)
    (mem : AlmostNets.HalfOpenCube x) :
    x ∈ (prefixBox a).carrier ↔ ∀ i, dyadicBin (a i).len (x i) (mem i)=(a i).addr := by
  apply forall_congr'
  intro i
  have pos : (0:ℝ)<2^(a i).len := by positivity
  change ((a i).addr.val:ℝ)/(2:ℝ)^(a i).len ≤ x i ∧ x i<((a i).addr.val+1)/(2:ℝ)^(a i).len ↔ _
  rw [div_le_iff₀ pos,lt_div_iff₀ pos,Fin.ext_iff]
  exact (Nat.floor_eq_iff (mul_nonneg (mem i).1 pos.le)).symm

/-- Append a distinct suffix within each fiber of a prefix-valued map. -/
theorem extend_prefixes {α : Type*} [Fintype α] {n s : ℕ} (key : α → BinaryWord n)
    (room : ∀ a, Fintype.card {x : α // key x=a} ≤ 2^s) :
    ∃ e : α ↪ BinaryWord (n+s), ∀ x,(e x).val/2^s=(key x).val := by
  let suffix (a) : {x : α // key x=a} ↪ BinaryWord s :=
    (Function.Embedding.nonempty_of_card_le (by simpa using room a)).some
  let e₁ := (Equiv.sigmaFiberEquiv key).symm.toEmbedding
  let e₂ : (Σ a, {x : α // key x=a}) ↪ (Σ _ : BinaryWord n, BinaryWord s) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl _) suffix
  let e₃ := (Equiv.sigmaEquivProd (BinaryWord n) (BinaryWord s)).toEmbedding
  let e₄ := (finProdFinEquiv.trans (finCongr (pow_add 2 n s).symm)).toEmbedding
  refine ⟨((e₁.trans e₂).trans e₃).trans e₄,?_⟩
  intro x
  change ((suffix (key x) ⟨x,rfl⟩).val+2^s*(key x).val)/2^s=_
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (suffix _ _).isLt,zero_add]

private theorem fiber_count {d : ℕ} (X : Finset (AlmostNets.Point d))
    (B : AlmostNets.BasicBox 2 d) {p : ↥X → Prop} [DecidablePred p] (test : ∀ x,p x ↔ x.val∈B.carrier) :
    Fintype.card {x : ↥X // p x} = B.count X := by
  let e : {x : ↥X // p x} ≃ ↥(X.filter (·∈B.carrier)) := {
    toFun x := ⟨x.val.val,mem_filter.mpr ⟨x.val.property,(test _).mp x.property⟩⟩
    invFun x := ⟨⟨x.val,(mem_filter.mp x.property).1⟩,(test _).mpr (mem_filter.mp x.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

private def slabPrefix {d : ℕ} (i : Fin d) (n : ℕ) (b : BinaryWord n) (j : Fin d) : Prefix :=
  if i=j then ⟨n,b⟩ else Prefix.empty

private theorem slab_level {d : ℕ} (i : Fin d) (n : ℕ) (b : BinaryWord n) :
    (prefixBox (slabPrefix i n b)).level=n := by
  simp [AlmostNets.BasicBox.level,prefixBox,slabPrefix,apply_ite,Prefix.empty]

private theorem mem_slab {d : ℕ} (i : Fin d) (n : ℕ) (b : BinaryWord n) (x : AlmostNets.Point d)
    (mem : AlmostNets.HalfOpenCube x) :
    x∈(prefixBox (slabPrefix i n b)).carrier ↔ dyadicBin n (x i) (mem i)=b := by
  rw [mem_prefixBox _ _ mem]
  let test (j : Fin d) (p : Prefix) := dyadicBin p.len (x j) (mem j)=p.addr
  change (∀ j,test j (slabPrefix i n b j)) ↔ _
  have own : slabPrefix i n b i=⟨n,b⟩ := if_pos rfl
  constructor
  · intro all
    have h := all i
    rwa [own] at h
  · intro eq j
    by_cases h : i=j
    · subst j
      rw [own]
      exact eq
    · rw [show slabPrefix i n b j=Prefix.empty from if_neg h]
      change (_ : Fin 1)=_
      exact Subsingleton.elim _ _

private theorem slab_count {d n : ℕ} {T ε : ℝ} {X : Finset (AlmostNets.Point d)}
    (net : AlmostNets.IsAlmostNet 2 n T ε X) (cube : ∀ x∈X, AlmostNets.HalfOpenCube x)
    (i : Fin d) (b : BinaryWord n) :
    let c := Fintype.card {x : ↥X // dyadicBin n (x.val i) (cube _ x.property i)=b}
    (1-ε)*T≤c ∧ (c:ℝ)≤(1+ε)*T := by
  dsimp only
  rw [fiber_count X (prefixBox (slabPrefix i n b)) (fun x => (mem_slab i n b x.val (cube _ x.property)).symm)]
  exact net.boxes _ (slab_level i n b)

/-- Each of the 2^n slabs in one coordinate is occupied. Their average
therefore forces T≥1 even when the input permits real multiplicities. -/
theorem almostNet_one_le {d n : ℕ} (hd : 0<d) {T ε : ℝ} {X : Finset (AlmostNets.Point d)}
    (net : AlmostNets.IsAlmostNet 2 n T ε X) (cube : ∀ x∈X, AlmostNets.HalfOpenCube x)
    (pos : 0<T) (small : ε<1) : 1≤T := by
  let i : Fin d := ⟨0,hd⟩
  let f (x : ↥X) := dyadicBin n (x.val i) (cube _ x.property i)
  have onto : Function.Surjective f := by
    intro b
    have h := (mul_pos (sub_pos.mpr small) pos).trans_le (slab_count net cube i b).1
    have positive : 0<Fintype.card {x : ↥X // f x=b} := by exact_mod_cast h
    obtain ⟨x,hx⟩ := Fintype.card_pos_iff.mp positive
    exact ⟨x,hx⟩
  have card : 2^n≤X.card := by simpa using Fintype.card_le_of_surjective f onto
  have copied : (2:ℝ)^n≤(X.card:ℝ) := by exact_mod_cast card
  rw [net.size] at copied
  exact (le_mul_iff_one_le_right (by positivity)).mp copied

/-- Reindex a continuous dyadic almost net by binary words of precisely
n+ceil(log₂ T)+1 digits. The original n-bit prefixes in every coordinate
are preserved, and all coordinate maps on the resulting set are injective. -/
theorem binary_reindex {d n : ℕ} (hd : 0<d) {T ε : ℝ} {X : Finset (AlmostNets.Point d)}
    (net : AlmostNets.IsAlmostNet 2 n T ε X) (cube : ∀ x∈X, AlmostNets.HalfOpenCube x)
    (pos : 0<T) (nonneg : 0≤ε) (small : ε<1) :
    let s := ⌈Real.logb 2 T⌉₊+1
    ∃ Y : Finset (BinaryPoint d (n+s)), Y.card=X.card ∧ BinaryAlmostNet Y n T ε ∧
      ∃ e : ↥X ↪ BinaryPoint d (n+s), Finset.univ.map e=Y ∧
        ∀ x i, (e x i).val/2^s=(dyadicBin n (x.val i) (cube _ x.property i)).val := by
  let s := ⌈Real.logb 2 T⌉₊+1
  let key (i : Fin d) (x : ↥X) := dyadicBin n (x.val i) (cube _ x.property i)
  have cap : T≤(2:ℝ)^⌈Real.logb 2 T⌉₊ := by
    calc
      T = (2:ℝ)^Real.logb 2 T := (Real.rpow_logb (by norm_num) (by norm_num) pos).symm
      _ ≤ _ := by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have room (i : Fin d) (b : BinaryWord n) : Fintype.card {x : ↥X // key i x=b}≤2^s := by
    have h := (slab_count net cube i b).2
    have size : (1+ε)*T≤(2:ℝ)^s := by
      dsimp [s]
      rw [pow_succ]
      nlinarith only [cap,mul_pos (sub_pos.mpr small) pos]
    exact_mod_cast h.trans size
  choose c first using fun i => extend_prefixes (key i) (room i)
  let e : ↥X ↪ BinaryPoint d (n+s) := ⟨fun x i => c i x,fun _ _ eq =>
    (c ⟨0,hd⟩).injective (congrFun eq ⟨0,hd⟩)⟩
  let Y := Finset.univ.map e
  have sz : Y.card=X.card := by simp [Y]
  change ∃ Y : Finset (BinaryPoint d (n+s)), _
  refine ⟨Y,sz,⟨pos,nonneg,small,?_,?_,?_⟩,e,rfl,fun x i => first i x⟩
  · rw [sz]
    exact_mod_cast net.size
  · intro i x hx z hz eq
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hz
    exact congrArg e ((c i).injective eq)
  · intro a fit
    let B := prefixBox a
    have test (x : ↥X) : (∀ i, (a i).Matches (e x i)) ↔ x.val∈B.carrier := by
      rw [mem_prefixBox _ _ (cube _ x.property)]
      apply forall_congr'
      intro i
      have h : (a i).len≤n := (single_le_sum (f:=fun j => (a j).len) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans fit
      have digit : (e x i).val/2^(n+s-(a i).len)=(dyadicBin (a i).len (x.val i) (cube _ x.property i)).val := by
        rw [←dyadicBin_prefix h,←first i x,Nat.div_div_eq_div_mul,←pow_add]
        congr 3
        omega
      change ((a i).len≤n+s ∧ _=_) ↔ _
      rw [digit,Fin.ext_iff,and_iff_right (by omega)]
    have count : (prefixCell Y a).card=B.count X := by
      calc
        _ = Fintype.card {x : ↥X // ∀ i,(a i).Matches (e x i)} := by
          simp only [prefixCell,Y,Finset.filter_map,Finset.card_map,Fintype.card_subtype,Function.comp_def]
        _ = _ := fiber_count X B test
    rw [count]
    exact AlmostNets.coarse_bounds net (by decide) hd B fit

end
end ConvexHoles
