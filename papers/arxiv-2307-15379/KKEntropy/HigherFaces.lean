import KKEntropy.Higher
import KKEntropy.Shearer

namespace KKEntropy.Higher
open Finset Real CliquePowers CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (C : Coloring V (k+1))

abbrev Face := Σ i : Fin (k+1), Ordered (edges C i) k

def faceTuple (f : Face C) : Fin k→V := Ordered.tuple f.2

theorem faceTuple_injective : Function.Injective (faceTuple C) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  obtain ⟨_,ha⟩ := (mem_edges C i a.1.val).mp a.1.property
  obtain ⟨_,hb⟩ := (mem_edges C j b.1.val).mp b.1.property
  have same : a.1.val=b.1.val := (Ordered.vertices a).symm.trans
    ((congrArg (univ.image ·) eq).trans (Ordered.vertices b))
  have ij := Option.some.inj (ha.symm.trans ((congrArg C same).trans hb))
  subst j
  have ab : a=b := Ordered.tuple_distinguishes (F := edges C i) eq
  subst b
  rfl

def faceIndex (w : Ordered (cliques C) (k+1)) : Equiv.Perm (Fin (k+1)) :=
  w.2.trans (labels C w.1.property).symm

def omitFace (w : Ordered (cliques C) (k+1)) (j : Fin (k+1)) : Face C := by
  let e := w.1.val.erase (Ordered.tuple w j)
  have memj : Ordered.tuple w j∈w.1.val := (w.2 j).property
  have ce : e.card=k := by dsimp [e]; rw [card_erase_of_mem memj,cliques_uniform C _ w.1.property]; simp
  have hc : e∈edges C (faceIndex C w j) := (mem_edges ..).mpr
    ⟨by simpa using ce,
      erase_color C w.1.property (w.2 j)⟩
  let f (a : Fin k) : e := ⟨Ordered.tuple w (j.succAbove a),mem_erase.mpr
    ⟨fun eq => Fin.succAbove_ne j a (Ordered.tuple_injective w eq),(w.2 _).property⟩⟩
  refine ⟨faceIndex C w j, ⟨e,hc⟩, Equiv.ofBijective f ?_⟩
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨fun a b eq => Fin.succAbove_right_injective (p := j) (Ordered.tuple_injective w (congrArg (fun t : e => (t.val : V)) eq)),?_⟩
  simp [ce]

@[simp] theorem omitFace_index (w : Ordered (cliques C) (k+1)) (j : Fin (k+1)) :
    (omitFace C w j).1 = faceIndex C w j := rfl

@[simp] theorem omitFace_tuple (w : Ordered (cliques C) (k+1)) (j : Fin (k+1)) (a : Fin k) :
    faceTuple C (omitFace C w j) a = Ordered.tuple w (j.succAbove a) := rfl

theorem omit_entropy (P : Law (Ordered (cliques C) (k+1))) (j : Fin (k+1)) :
    restrictedH P Ordered.tuple (univ.erase j) = nats (push P (fun w => omitFace C w j)) := by
  apply nats_fibers
  intro a b
  constructor
  · intro e
    apply faceTuple_injective
    funext p
    exact congrFun e ⟨j.succAbove p,mem_erase.mpr ⟨Fin.succAbove_ne j p,mem_univ _⟩⟩
  · intro e
    funext p
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (mem_erase.mp p.property).1
    have h := congrFun (congrArg (faceTuple C) e) i
    simpa only [omitFace_tuple,hi] using h

omit [DecidableEq V] in
theorem edges_uniform (i : Fin (k+1)) : Uniform (edges C i) k :=
  fun e he => by simpa using ((mem_edges ..).mp he).1

private theorem face_card_pos (ne : (cliques C).Nonempty) (i : Fin (k+1)) :
    0 < Fintype.card (Ordered (edges C i) k) :=
  Fintype.card_pos_iff.mpr (Ordered.inhabited (edge_nonempty C ne i) (edges_uniform C i))

/-- Choose a color uniformly, then order a uniformly chosen edge of that color. -/
def faceReference (ne : (cliques C).Nonempty) : Law (Face C) where
  mass f := ((k+1:ℕ):ℝ)⁻¹ * (Fintype.card (Ordered (edges C f.1) k):ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    classical
    rw [Fintype.sum_sigma]
    have pos (i : Fin (k+1)) : (Fintype.card (Ordered (edges C i) k):ℝ)≠0 :=
      (Nat.cast_pos.mpr (face_card_pos C ne i)).ne'
    have inner (i : Fin (k+1)) :
        (∑ _w : Ordered (edges C i) k, ((k+1:ℕ):ℝ)⁻¹*(Fintype.card (Ordered (edges C i) k):ℝ)⁻¹)
          = ((k+1:ℕ):ℝ)⁻¹ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,mul_inv_cancel₀ (pos i),mul_one]
    simp only [inner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

theorem omit_entropy_le (P : Law (Ordered (cliques C) (k+1))) (ne : (cliques C).Nonempty)
    (j : Fin (k+1)) :
    restrictedH P Ordered.tuple (univ.erase j) ≤
      ∑ w, P.mass w * (log (k+1).factorial + log (edges C (faceIndex C w j)).card) := by
  rw [omit_entropy]
  let obs := fun w => omitFace C w j
  let Q := faceReference C ne
  have pos (f : Face C) : 0 < Q.mass f := mul_pos (inv_pos.mpr (by positivity))
    (inv_pos.mpr (Nat.cast_pos.mpr (face_card_pos C ne f.1)))
  have bound := (gibbs (push P obs) Q (fun f _ => pos f)).1
  rw [push_expect P obs (fun f => log (Q.mass f)),←sum_neg_distrib] at bound
  apply bound.trans_eq
  apply sum_congr rfl
  intro w _
  have ek : ((edges C (faceIndex C w j)).card:ℝ)≠0 :=
    (Nat.cast_pos.mpr (card_pos.mpr (edge_nonempty C ne _))).ne'
  have fk : (k.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have sk : ((k+1:ℕ):ℝ)≠0 := by positivity
  change -(P.mass w * log (((k+1:ℕ):ℝ)⁻¹ *
    (Fintype.card (Ordered (edges C (faceIndex C w j)) k):ℝ)⁻¹)) = _
  rw [Ordered.card (edges_uniform C _), Nat.cast_mul,log_mul (inv_ne_zero sk)
    (inv_ne_zero (mul_ne_zero fk ek)),log_inv,log_inv,log_mul fk ek,
    Nat.factorial_succ,Nat.cast_mul,log_mul sk fk]
  ring

end
end KKEntropy.Higher
