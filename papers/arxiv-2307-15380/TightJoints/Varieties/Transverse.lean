import TightJoints.Varieties.Decomposition
import TightJoints.Varieties.Parametrization
import TightJoints.Varieties.Joints
import KKEntropy.Joints.Axis

namespace TightJoints.Varieties
open Curves Module MvPolynomial Finset KKEntropy.Joints
noncomputable section
variable {K L : Type*} [Field K] {d s : ℕ}

private theorem sum_parameters (D : Fin s→Fin d→Ambient d K)
    (v : Fin s→Fin d→Point d K)
    (lin : ∀ i j,D i j-linearPart (fun t => v i t j)∈(originIdeal d K)^2)
    (all : ∀t, (∑i,v i t)=axis t) (j : Fin d) :
    (∑i,D i j)-X j ∈ (originIdeal d K)^2 := by
  classical
  have h := ((originIdeal d K)^2).sum_mem (t:=univ) (fun i _ => lin i j)
  rw [sum_sub_distrib] at h
  suffices ∑i,linearPart (fun t => v i t j)=X j by rwa [this] at h
  unfold linearPart
  rw [sum_comm]
  simp only [←sum_mul,←map_sum]
  have he (t : Fin d) : (∑ i,v i t j)=(axis t : Point d K) j := by
    simpa only [sum_apply] using congrFun (all t) j
  simp [he,axis,Pi.single_apply,ite_mul]

private theorem sum_detects (D : Fin s→Fin d→Ambient d K) (p : Point d K)
    (center : ∀ i j,D i j∈originIdeal d K)
    (linear : ∀j,(∑i,D i j)-X j∈(originIdeal d K)^2)
    (a : Fin d→₀ℕ) (f : Ambient d K) (van : Kakeya.Vanishes a.degree p f)
    (live : eval p (Kakeya.hasse a f)≠0) :
    coeff a (aeval (fun j => MvPolynomial.C (p j)+∑i,D i j) f)≠0 := by
  classical
  let E (j : Fin d) := ∑i,D i j
  let g := Kakeya.shift p f
  have hg : g∈(originIdeal d K)^a.degree := by
    apply (Kakeya.vanishes_iff_mem _ _ _).mp
    intro b low
    rw [Kakeya.eval_hasse,origin_shift]
    exact (Kakeya.eval_hasse p b f).symm.trans (van b low)
  have sub := leading_substitution E (X : Fin d→Ambient d K)
    (fun j => (originIdeal d K).sum_mem (fun i _ => center i j))
    (fun j => by change eval (0 : Point d K) (X j)=0; simp) linear g hg
  have eq : (aeval (R := K) E).comp (Kakeya.shift p).toAlgHom=aeval (fun j => MvPolynomial.C (p j)+E j) := by
    ext j; simp [Kakeya.shift]
  have same := low_coeff_zero (a:=a) (Nat.lt_succ_self _) sub
  change coeff a (aeval E (Kakeya.shift p f)-aeval X g)=0 at same
  rw [coeff_sub,sub_eq_zero,show aeval E (Kakeya.shift p f)=_ from AlgHom.congr_fun eq f] at same
  have goal : coeff a g≠0 := by simpa only [g,Kakeya.eval_hasse] using live
  rw [same]
  have iden : aeval (R := K) (X : Fin d→Ambient d K)=AlgHom.id K _ := by ext i; simp
  simpa only [iden,AlgHom.id_apply] using goal

/-- At the first nonzero homogeneous part of a polynomial, transverse
smooth varieties supply one detecting local functional per tangent block.
This is the local step of Tidor–Yu–Zhao's variety vanishing lemma. -/
theorem transverse_detect (V : Fin s → Variety K d) (p : Point d K)
    (hp : ∀ i,(V i).On p) (smooth : ∀ i,(V i).SmoothAt p (hp i))
    (b : Basis (Σ i : Fin s, Fin (V i).dim) K (Point d K))
    (tangent : ∀i j,b ⟨i,j⟩∈(V i).tangent p)
    (a : Fin d→₀ℕ) (f : Ambient d K) (van : Kakeya.Vanishes a.degree p f)
    (live : eval p (Kakeya.hasse a f)≠0) :
    ∃ (r : Fin s→ℕ) (O : Fin s→End K (Ambient d K)),
      (∑i,r i)=a.degree ∧ (∀i,O i∈operators d K (r i)) ∧
      (∀ i g,(V i).restrict g∈((V i).pointIdeal p (hp i))^(r i+1) → eval p (O i g)=0) ∧
      eval p ((List.ofFn O).prod f)≠0 := by
  classical
  let v (i : Fin s) (t : Fin d) := ∑ j, (b.repr (axis t) ⟨i,j⟩) • b ⟨i,j⟩
  have tv (i t) : v i t∈(V i).tangent p := (V i).tangent p |>.sum_mem
    (fun j _ => ((V i).tangent p).smul_mem _ (tangent i j))
  have all (t) : ∑i,v i t=axis t := by
    unfold v
    simpa only [Fintype.sum_sigma] using b.sum_repr (axis t)
  choose D lin equations using fun i => (V i).parameters p (hp i) (smooth i) (v i) (tv i)
    (r:=a.degree+2) (by omega)
  have center (i j) := Variety.parameter_displacement (lin i) j
  have nz := sum_detects D p center (sum_parameters D v lin all) a f van live
  obtain ⟨c,count,found⟩ := extract_mixed D a p f nz
  refine ⟨fun i => (c i).degree,fun i => translationCoeff (D i) (c i),count,
    fun i => translation_order _ (center i) _,?_,found⟩
  intro i g h
  rw [eval_translationCoeff]
  have le : (c i).degree≤a.degree := count ▸ single_le_sum (f:=fun j => (c j).degree) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact low_coeff_zero (Nat.lt_succ_self _) ((V i).parameters_respect p (hp i) (D i) (by omega) (center i) (equations i) h)

end
end TightJoints.Varieties
