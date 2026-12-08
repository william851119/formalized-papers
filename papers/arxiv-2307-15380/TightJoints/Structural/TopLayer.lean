import TightJoints.Structural.Precision

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset Filter
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

/-- Data chosen on page 25: a nonzero coefficient of near-apex total order,
maximal in the common-line coordinate among coefficients of that total order. -/
structure TopLayer (C : Configuration K P L d) (M : ℝ) (pr : Precision d M)
    (n : ℕ) (p : P) (i : Fin d) (f : Poly (Fin d) K) (a : Exponent d) : Prop where
  positive : 0<n
  nonzero : C.jet p a f≠0
  degree : f.totalDegree≤n
  jets : ∀v,Vanishes ⌈((1-pr.ε)*d/M)*n⌉₊ (C.point v) f
  low : ((1-pr.ε)*d/M)*n≤a.degree
  high : (a.degree:ℝ)≤d*n/M
  maximal : ∀b,b.degree=a.degree → C.jet p b f≠0 → b i≤a i

theorem exists_top_layer {M : ℝ} (tight : Tight C M) (hd : 0<d) (pr : Precision d M)
    (p : P) (i : Fin d) :
    ∃ (n : ℕ) (f : Poly (Fin d) K) (a : Exponent d),TopLayer C M pr n p i f a := by
  let o : P→ℕ := fun x => ((Fintype.equivFin P) x).val
  have h := ((lemma4_4 tight hd pr.positive pr.small p).and (eventually_gt_atTop (0:ℕ))).exists
  obtain ⟨n,⟨cut,f,hf⟩,npos⟩ := h
  obtain ⟨t,stop,ct⟩ := cut o
  have sep := hf o t ct
  obtain ⟨a,ha,nz⟩ := sep.new_jet
  obtain ⟨full,late⟩ := mem_sdiff.mp ha
  obtain ⟨ad,s,hs,_,lines⟩ := mem_filter.mp full
  have bound : ⌈((1-pr.ε)*d/M)*n⌉₊≤a.degree := by
    by_contra! early
    rw [←ct p,←hs] at early
    have st := (stage_lt_iff_order (fun (_ : P) => one_pos) o p s t).mpr early
    exact late (mem_filter.mpr ⟨ad,s,hs,st,lines⟩)
  have hi := order_le_apex tight hd p (recorded_subset C n _ (fun _ => one_pos) o p _ full)
  let T := (boundedExponents d n).filter fun b => b.degree=a.degree ∧ C.jet p b f≠0
  have mem (b : Exponent d) : b∈T ↔ b.degree=a.degree ∧ C.jet p b f≠0 := by
    simp only [T,mem_filter,mem_boundedExponents,and_iff_right_iff_imp]
    intro eq
    rw [eq.1]
    exact mem_boundedExponents.mp ad
  obtain ⟨b,hb,max⟩ := exists_max_image T (fun b => b i) ⟨a,(mem a).mpr ⟨rfl,nz⟩⟩
  obtain ⟨ord,nzb⟩ := (mem b).mp hb
  refine ⟨n,f,b,⟨npos,nzb,sep.2.1,sep.point_order stop ct,?_,ord ▸ hi,?_⟩⟩
  · rw [ord]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr bound)
  · intro u size nonzero
    exact max u ((mem u).mpr ⟨size.trans ord,nonzero⟩)

theorem TopLayer.coordinates {M : ℝ} {pr : Precision d M} {n : ℕ} {p : P} {i : Fin d}
    {f : Poly (Fin d) K} {a : Exponent d} (top : TopLayer C M pr n p i f a)
    (tight : Tight C M) (hd : 0<d) (nontrivial : (d:ℝ)<M) {b : Exponent d}
    (same : b.degree=a.degree) (nz : C.jet p b f≠0) (j : Fin d) :
    |(b j:ℝ)-n/M|≤pr.localError*n :=
  pr.local_close tight hd nontrivial top.degree top.jets nz (same ▸ top.low) (same ▸ top.high) j

theorem TopLayer.transverse_size {M : ℝ} {pr : Precision d M} {n : ℕ} {p : P} {i : Fin d}
    {f : Poly (Fin d) K} {a : Exponent d} (top : TopLayer C M pr n p i f a)
    (tight : Tight C M) (hd : 0<d) (nontrivial : (d:ℝ)<M) :
    ((d:ℝ)-1)*(1/M-pr.localError)*n≤((a.erase i).degree:ℝ) ∧
      ((a.erase i).degree:ℝ)≤((d:ℝ)-1)*(1/M+pr.localError)*n := by
  let T := (univ : Finset (Fin d)).erase i
  have ord : (a.erase i).degree=∑j∈T,a j := by
    rw [erase_degree,Finsupp.degree_eq_sum,←sum_erase_add univ a (mem_univ i)]
    simp [T]
  have count : (T.card:ℝ)=d-1 := by simp [T,Nat.cast_sub hd]
  have near (j : Fin d) := abs_le.mp (top.coordinates tight hd nontrivial rfl top.nonzero j)
  have left := sum_le_sum (s:=T) (fun j _ => (show (1/M-pr.localError)*n≤a j by
    have h := (near j).1; simp only [div_eq_mul_inv,one_mul] at h ⊢; linarith))
  have right := sum_le_sum (s:=T) (fun j _ => (show (a j:ℝ)≤(1/M+pr.localError)*n by
    have h := (near j).2; simp only [div_eq_mul_inv,one_mul] at h ⊢; linarith))
  rw [sum_const,nsmul_eq_mul,count,←Nat.cast_sum,←ord] at left right
  constructor <;> linarith

end
end TightJoints.Structural
