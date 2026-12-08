import EntropyTuran.Tents.CutMixture
import Mathlib.Data.Finset.Sort

namespace EntropyTuran.Tents
open Finset Function
open scoped Classical
noncomputable section

/-- Zero-based location of the jth cutoff. Thus `start δ 0 = 0`. -/
def start (δ : ℕ → ℕ) (j : ℕ) := ∑ t ∈ range j,δ t

theorem start_succ (δ : ℕ → ℕ) (j : ℕ) : start δ (j+1) = start δ j + δ j := sum_range_succ ..
theorem start_strict {δ : ℕ → ℕ} (pos : ∀ j,0 < δ j) : StrictMono (start δ) :=
  strictMono_nat_of_lt_succ (fun j => by rw [start_succ]; exact Nat.lt_add_of_pos_right (pos j))

def cutOrder {i N : ℕ} (δ : ℕ → ℕ) (pos : ∀j,0 < δ j) (room : start δ i < N) :
    Fin (i+1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun j => ⟨start δ j.val,lt_of_le_of_lt ((start_strict pos).monotone
    (Nat.le_of_lt_succ j.isLt)) room⟩) (fun _ _ lt => (start_strict pos) lt)

def cutsOf {i N : ℕ} (δ : ℕ → ℕ) (pos : ∀j,0 < δ j) (room : start δ i < N) :=
  univ.map (cutOrder δ pos room).toEmbedding

theorem cuts_count {i N : ℕ} (δ : ℕ → ℕ) (pos : ∀j,0 < δ j) (room : start δ i < N) :
    (cutsOf δ pos room).card = i+1 := by simp [cutsOf]

theorem cuts_first {i N : ℕ} (δ : ℕ → ℕ) (pos : ∀j,0 < δ j) (room : start δ i < N) :
    ∃ m ∈ cutsOf δ pos room,m.val=0 :=
  ⟨cutOrder δ pos room 0,mem_map_of_mem _ (mem_univ _),by simp [cutOrder,start]⟩

theorem cuts_recover {i N : ℕ} {δ ε : ℕ → ℕ} (dp : ∀ j,0 < δ j) (ep : ∀ j,0 < ε j)
    (dr : start δ i < N) (er : start ε i < N) (eq : cutsOf δ dp dr = cutsOf ε ep er) :
    ∀ j < i,δ j=ε j := by
  have same (j : Fin (i+1)) : cutOrder δ dp dr j = cutOrder ε ep er j := by
    let T := cutsOf δ dp dr
    have count : T.card = i+1 := cuts_count ..
    have unique (f : Fin (i+1) ↪o Fin N) (image : univ.map f.toEmbedding = T) :
        f = T.orderEmbOfFin count := by
      have all (x) : f x ∈ T := image ▸ mem_map_of_mem _ (mem_univ x)
      exact RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique count all f.strictMono))
    exact congrArg (fun f : Fin (i+1) ↪o Fin N => f j)
      ((unique _ rfl).trans (unique _ eq.symm).symm)
  intro j hj
  have a : start δ j = start ε j := congrArg Fin.val (same ⟨j,by omega⟩)
  have b : start δ (j+1) = start ε (j+1) := congrArg Fin.val (same ⟨j+1,by omega⟩)
  rw [start_succ,start_succ,a] at b
  omega

theorem cut_tail {i N : ℕ} (δ : ℕ → ℕ) (pos : ∀ j,0 < δ j) (room : start δ i < N)
    (m : Fin N) (j : ℕ) (le : j ≤ i) (lo : start δ j ≤ m.val)
    (hi : j < i → m.val < start δ (j+1)) :
    ((cutsOf δ pos room).filter (m < ·)).card = i-j := by
  let f := cutOrder δ pos room
  let a : Fin (i+1) := ⟨j,by omega⟩
  have order (t : Fin (i+1)) : m < f t ↔ a < t := by
    change m.val < start δ t.val ↔ j < t.val
    constructor
    · intro h
      by_contra! no
      exact (lt_of_lt_of_le h ((start_strict pos).monotone no)).not_ge lo
    · intro lt
      exact lt_of_lt_of_le (hi (by have := t.isLt; omega)) ((start_strict pos).monotone lt)
  have eq : (cutsOf δ pos room).filter (m < ·) = (Ioi a).map f.toEmbedding := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,_,rfl⟩ := mem_map.mp (mem_filter.mp hx).1
      exact mem_map.mpr ⟨t,mem_Ioi.mpr ((order t).mp (mem_filter.mp hx).2),rfl⟩
    · intro hx
      obtain ⟨t,lt,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_map_of_mem _ (mem_univ _),(order t).mpr (mem_Ioi.mp lt)⟩
  rw [eq,card_map,Fin.card_Ioi]
  simp only [a,Nat.add_sub_cancel]

theorem sum_runs (f g : ℕ → ℝ) (δ : ℕ → ℕ) {i N : ℕ} (room : start δ i ≤ N)
    (blocks : ∀ j < i, ∀ m, start δ j ≤ m → m < start δ (j+1) → f m = g j)
    (last : ∀ m, start δ i ≤ m → m < N → f m = g i) :
    ∑ m ∈ range N, f m = (∑ j ∈ range i,(δ j:ℝ)*g j) + ((N-start δ i : ℕ):ℝ)*g i := by
  have before (j : ℕ) (le : j ≤ i) :
      ∑ m ∈ range (start δ j),f m = ∑ t ∈ range j,(δ t:ℝ)*g t := by
    induction j with
    | zero => simp [start]
    | succ j ih =>
      rw [start_succ,sum_range_add,ih (by omega),sum_range_succ]
      congr 1
      calc
        _ = ∑ _m ∈ range (δ j),g j := sum_congr rfl (fun m hm => blocks j (by omega) _ (by omega)
          (by rw [start_succ]; have := mem_range.mp hm; omega))
        _ = _ := by simp
  conv_lhs => rw [show N=start δ i+(N-start δ i) by omega,sum_range_add,before i le_rfl]
  congr 1
  calc
    _ = ∑ _m ∈ range (N-start δ i),g i := sum_congr rfl (fun m hm =>
      last _ (by omega) (by have := mem_range.mp hm; omega))
    _ = _ := by simp

end
end EntropyTuran.Tents
