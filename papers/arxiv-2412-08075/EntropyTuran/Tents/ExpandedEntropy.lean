import EntropyTuran.Tents.ExpandedForest
import EntropyTuran.Tents.CutMixture

namespace EntropyTuran.Tents.Expanded
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Finset (Finset V)}
    {k c d N : ℕ}

def shortRoot (d c N : ℕ) : Finset (CutVertex c N) := cutSet (initial d c) ∅
def shortPetal (d c : ℕ) (m : Fin N) := insert (wing m : CutVertex c N) (shortRoot d c N)

private theorem full_face (le : d≤c) (big : c+1≤k) (short : d+2≤k) (t : Fin N) :
    (forest le big short t).face (roots c N) := by
  apply Or.inr
  exact ⟨wing t,cut_subset (fun v _=>(cw t v t).mpr (Or.inl rfl)) (fun _ h=>(wing_not_roots _ h).elim)⟩

private theorem petal_face' (le : d≤c) (big : c+1≤k) (short : d+2≤k) (t m : Fin N) :
    (forest le big short t).face (shortPetal d c m) := by
  apply Or.inr
  refine ⟨wing m,insert_subset ((ww t m m).mpr (Or.inl rfl)) ?_⟩
  exact cut_subset (fun v h=>(cw t v m).mpr (Or.inr (mem_initial.mp (core_mem_cut .. |>.mp h))))
    (fun _ h=>(notMem_empty _ (wing_mem_cut .. |>.mp h)).elim)

theorem entropy_forest (P : Law (Ordered G k)) (t : Fin N) (le : d≤c) :
    (∑v : CutVertex c N, increment P (bag d t v).card) =
      faceEntropy P c + increment P (c+1) + t.val*increment P (d+2) +
        (N-1-t.val : ℕ)*increment P (d+1) := by
  let e : (Fin c ⊕ Fin N) ≃ CutVertex c N := Equiv.refl _
  rw [←e.sum_comp,Fintype.sum_sum_type]
  change (∑v : Fin c,increment P (bag d t (core v)).card) +
    (∑m : Fin N,increment P (bag d t (wing m : CutVertex c N)).card)=_
  simp only [card_core]
  have coreH : (∑v : Fin c,increment P (v.val+1))=faceEntropy P c := by
    rw [Fin.sum_univ_eq_sum_range (fun v=>increment P (v+1)) c]
    simp only [increment,Nat.add_sub_cancel,sum_range_sub,faceEntropy_zero,sub_zero]
  have one (m : Fin N) : increment P (bag d t (wing m : CutVertex c N)).card =
      (if m=t then increment P (c+1) else 0) +
      (if m<t then increment P (d+2) else 0) +
      (if t<m then increment P (d+1) else 0) := by
    rw [card_wing le]
    rcases lt_trichotomy m t with lt|rfl|gt
    · simp [lt,lt.ne,lt.not_gt]
    · simp
    · simp [gt,gt.ne',gt.not_gt]
  have before : (univ.filter (fun m : Fin N=>m<t))=Iio t := by ext m; simp
  have after : (univ.filter (fun m : Fin N=>t<m))=Ioi t := by ext m; simp
  simp only [one,sum_add_distrib,sum_ite_eq',mem_univ,if_true,coreH]
  simp only [sum_ite, sum_const_zero,add_zero,before,after,sum_const,Fin.card_Iio,Fin.card_Ioi,nsmul_eq_mul]
  ring

private theorem upper (P : Law (Ordered G k)) (R : Law (CutVertex c N→V))
    (base : nats (push R (fun z (j : roots c N)=>z j))=faceEntropy P c)
    (shortBase : nats (push R (fun z (j : shortRoot d c N)=>z j))=faceEntropy P d)
    (petals : ∀m : Fin N,nats (push R (fun z (j : shortPetal d c m)=>z j))=faceEntropy P (d+1)) :
    nats R≤faceEntropy P c + N*increment P (d+1) := by
  let full (z : CutVertex c N→V) := fun j : roots c N=>z j
  let small (z : CutVertex c N→V) := fun j : shortRoot d c N=>z j
  let X (z : CutVertex c N→V) (m : Fin N) := z (wing m)
  have cap := shared_entropy R full X
  have inj : Injective (fun z=>(full z,X z)) := by
    intro z y eq
    funext v
    cases v with
    | inl a => exact congrFun (congrArg Prod.fst eq) ⟨core a,(core_mem_cut ..).mpr (mem_univ a)⟩
    | inr m => exact congrFun (congrArg Prod.snd eq) (OrderDual.ofDual m)
  have sub : shortRoot d c N⊆roots c N := by
    apply cut_subset (fun a _=>(core_mem_cut ..).mpr (mem_univ a))
    exact fun _ h=>(notMem_empty _ ((wing_mem_cut ..).mp h)).elim
  have one (m : Fin N) : given R (fun z=>X z m) full ≤ increment P (d+1) := by
    have finer := KKEntropy.given_finer R (fun z=>X z m) small full
      (fun a b eq=>funext fun j=>congrFun eq ⟨j.val,sub j.prop⟩)
    have joint := nats_fibers R (fun z=>(small z,X z m)) (fun z (j : shortPetal d c m)=>z j) (by
      intro a b
      constructor
      · intro eq; funext u
        rcases mem_insert.mp u.prop with h|h
        · simpa only [h] using congrArg Prod.snd eq
        · exact congrFun (congrArg Prod.fst eq) ⟨_,h⟩
      · intro eq
        exact Prod.ext (funext fun j=>congrFun eq ⟨_,mem_insert_of_mem j.prop⟩) (congrFun eq ⟨_,mem_insert_self ..⟩))
    apply finer.trans_eq
    simp only [given,joint,petals,small,shortBase,increment,Nat.add_sub_cancel]
  rw [nats_push_inj _ _ inj,show nats (push R full)=_ from base] at cap
  have total := sum_le_sum (s:=(univ : Finset (Fin N))) (fun m _=>one m)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  exact cap.trans (add_le_add_right total _)

/-- Equations (8.2) and (8.3) combined before dividing by the common
exponential factor. -/
theorem finite_mixture (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (le : d≤c) (big : c+1≤k) (short : d+2≤k) [Nonempty (Fin N)]
    {a : ℕ} (apos : 0<a) (cap : ∀z : CutVertex c N→V,
      (univ.filter (fun t : Fin N=>PartialHom (forest le big short t).face G z)).card≤a) :
    (∑t : Fin N,exp (faceEntropy P c+increment P (c+1)+t.val*increment P (d+2)+
      (N-1-t.val : ℕ)*increment P (d+1))) ≤ a*exp (faceEntropy P c+N*increment P (d+1)) := by
  choose Q hom edges ent using fun t=>sample_all P symm (forest le big short t)
  have overlap : overlapAtMost a Q := by
    intro z
    apply le_trans (card_le_card ?_) (cap z)
    intro t h
    exact mem_filter.mpr ⟨mem_univ _,hom t z (mem_filter.mp h).2⟩
  obtain ⟨w,_,lower⟩ := lemma3_9 apos Q overlap
  have face (E : Finset (CutVertex c N)) (h : ∀t : Fin N,(forest le big short t).face E) :
      nats (push (mixture w Q) (fun z (v : E)=>z v))=faceEntropy P E.card := by
    let t := Classical.arbitrary (Fin N)
    have count := (forest le big short t).size (h t)
    rw [common_marginal _ _ _ (faceLaw P E count) (fun p=>edges p E (h p)),nats_faceLaw P symm]
  have pet (m : Fin N) := face (shortPetal d c m) (fun t=>petal_face' le big short t m)
  have shortFaces (t : Fin N) := (forest le big short t).downward (subset_insert _ _) (petal_face' le big short t t)
  have small := face (shortRoot d c N) shortFaces
  have smallCard : (shortRoot d c N).card=d := by simp [shortRoot,cutSet_card,card_initial le]
  have petCard (m : Fin N) : (shortPetal d c m).card=d+1 := by
    have no : wing m∉shortRoot d c N := fun h=>notMem_empty _ ((wing_mem_cut ..).mp h)
    rw [shortPetal,card_insert_of_notMem no,smallCard]
  have capH := upper P (mixture w Q)
    ((face (roots c N) (full_face le big short)).trans (congrArg _ (roots_card ..)))
    (small.trans (congrArg _ smallCard)) (fun m=>(pet m).trans (congrArg _ (petCard m)))
  have value (t : Fin N) := (ent t).trans (entropy_forest P t le)
  simp only [value] at lower
  exact lower.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr capH) (Nat.cast_nonneg _))

end
end EntropyTuran.Tents.Expanded
