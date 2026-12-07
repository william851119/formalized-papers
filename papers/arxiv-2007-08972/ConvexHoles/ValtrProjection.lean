import ConvexHoles.ValtrRamsey
import ConvexHoles.FacetSupport
import ConvexHoles.HoleCount
import ConvexHoles.ExposedPair

namespace ConvexHoles
open Finset Module Set
open scoped Classical
noncomputable section
variable {d : ℕ}

/-- Signed area after projecting two chosen linear coordinates. -/
def projectedTurn (L G : Dual ℝ (Space d)) (a b c : Space d) : ℝ :=
  (L b-L a)*(G c-G a)-(G b-G a)*(L c-L a)

private theorem turn_cyclic (L G : Dual ℝ (Space d)) (a b c : Space d) :
    projectedTurn L G a b c=projectedTurn L G b c a := by dsimp [projectedTurn]; ring

private def signedCoordinate (color : Fin d × Bool) : Dual ℝ (Space d) :=
  if color.2 then (EuclideanSpace.proj color.1).toLinearMap else -(EuclideanSpace.proj color.1).toLinearMap

/-- For each three successive points one of the signed coordinate
projections with the first fixed linear coordinate has a positive turn. -/
private theorem positive_projection {V : Finset (Space d)} (gp : GeneralPosition V) (hd : 2≤d)
    (L : Dual ℝ (Space d)) {a b c : Space d} (ha : a∈V) (hb : b∈V) (hc : c∈V)
    (ab : L a<L b) (bc : L b<L c) :
    ∃col : Fin d × Bool,0<projectedTurn L (signedCoordinate col) a b c := by
  have ne {x y : Space d} (h : L x<L y) : x≠y := fun eq => h.ne (congrArg L eq)
  have pair : ({a,b}:Finset _)⊆V := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact ha
    · exact Finset.mem_singleton.mp h ▸ hb
  obtain ⟨g,flat,high⟩ := separate_selected gp pair (by simpa [ne ab] using hd)
    (b:=a) (by simp) hc (by simp [(ne bc).symm,(ne (ab.trans bc)).symm])
  have e : g b=g a := flat b (by simp)
  let u : Space d := (L b-L a) • (c-a) - (L c-L a) • (b-a)
  have nz : u≠0 := by
    intro zero
    have h := congrArg g zero
    simp only [u,map_sub,map_smul,smul_eq_mul,map_zero,e,sub_self,mul_zero,sub_zero] at h
    exact (mul_pos (sub_pos.mpr ab) (sub_pos.mpr high)).ne' h
  have some : ∃i : Fin d,u i≠0 := by
    by_contra! all
    apply nz
    ext i
    exact all i
  obtain ⟨i,hi⟩ := some
  have raw : u i=(L b-L a)*(c i-a i)-(b i-a i)*(L c-L a) := by
    change (L b-L a)*(c i-a i)-(L c-L a)*(b i-a i)=_
    ring
  rcases lt_or_gt_of_ne hi with neg|pos
  · refine ⟨(i,false),?_⟩
    change 0<(L b-L a)*(-c i-(-a i))-(-b i-(-a i))*(L c-L a)
    rw [raw] at neg
    linarith only [neg]
  · exact ⟨(i,true),by change 0<(L b-L a)*(c i-a i)-(b i-a i)*(L c-L a); rwa [←raw]⟩

/-- An ordered set whose projected triples all have positive turn is
in convex position in the original space. The projection itself need
not be injective outside the finite set. -/
theorem convexPosition_of_positive_turns (S : Finset (Space d)) (L G : Dual ℝ (Space d))
    (inj : Set.InjOn L (S : Set _))
    (turns : ∀a∈S,∀b∈S,∀c∈S,L a<L b → L b<L c → 0<projectedTurn L G a b c) : ConvexPosition S := by
  intro b hb
  let prior := S.filter (fun x => L x<L b)
  by_cases ex : prior.Nonempty
  · obtain ⟨a,old,closest⟩ := exists_max_image prior L ex
    obtain ⟨ha,ab⟩ := mem_filter.mp old
    let F : Dual ℝ (Space d) := (L b-L a) • G - (G b-G a) • L
    let h := F.toAffineMap - AffineMap.const ℝ (Space d) (F a)
    have formula (x : Space d) : h x=projectedTurn L G a b x := by
      change (L b-L a)*G x-(G b-G a)*L x-((L b-L a)*G a-(G b-G a)*L a)=_
      unfold projectedTurn
      ring
    have side (x) (hx : x∈S) (xa : x≠a) (xb : x≠b) : 0<h x := by
      rw [formula]
      have ax : L x≠L a := fun eq => xa (inj hx ha eq)
      have bx : L x≠L b := fun eq => xb (inj hx hb eq)
      rcases lt_or_gt_of_ne bx with lo|hi
      · have before := lt_of_le_of_ne (closest x (mem_filter.mpr ⟨hx,lo⟩)) ax
        exact (turn_cyclic L G x a b) ▸ turns x hx a ha b hb before ab
      · exact turns a ha b hb x hx ab hi
    by_contra inner
    have bh : (-h) b=0 := by simp [formula,projectedTurn]; ring
    have ah : (-h) a=0 := by simp [formula,projectedTurn]
    obtain ⟨p,hp,neg⟩ := inner_has_positive_height hb inner (fun eq => ab.ne (congrArg L eq.symm))
      (-h) bh ah (fun x hx zero => by
        by_contra! other
        exact (side x hx other.2 other.1).ne' (by simpa using zero))
    by_cases pb : p=b
    · exact neg.ne' (pb ▸ bh)
    by_cases pa : p=a
    · exact neg.ne' (pa ▸ ah)
    exact (not_lt_of_gt (side p hp pa pb)) (by simpa using neg)
  · apply (extreme_iff_not_in_erase hb).mpr
    have sub : (S.erase b:Set (Space d))⊆L ⁻¹' Set.Ioi (L b) := by
      intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      have le : L b≤L x := le_of_not_gt (fun lt => ex ⟨x,mem_filter.mpr ⟨mem,lt⟩⟩)
      exact lt_of_le_of_ne le (fun eq => ne (inj mem hb eq.symm))
    exact fun inHull => lt_irrefl (L b) (convexHull_min sub ((convex_Ioi _).affine_preimage L.toAffineMap) inHull)

/-- In every fixed dimension at least two, sufficiently many points in
general position contain an arbitrary prescribed number in convex position. -/
theorem large_convex_subset {d : ℕ} (hd : 2≤d) (m : ℕ) :
    ∃N : ℕ,∀V : Finset (Space d),N≤V.card → GeneralPosition V → ∃S⊆V,S.card=m ∧ ConvexPosition S := by
  let C := Fin d × Bool
  letI : NeZero d := ⟨by omega⟩
  refine ⟨orderedTripleBound (Fintype.card C) m,fun V large gp => ?_⟩
  obtain ⟨L,inj⟩ := separating_functional V
  letI := LinearOrder.lift' (fun p : ↥V => L p.val) (fun a b e => Subtype.ext (inj a.property b.property e))
  let f (a b c : ↥V) : C := if h : ∃i : C,0<projectedTurn L (signedCoordinate i) a b c
    then h.choose else (⟨0,by omega⟩,false)
  obtain ⟨T,_,size,col,agree⟩ := homogeneous_triples f m univ (by simpa using large)
  let S := T.map (Function.Embedding.subtype _)
  have subset : S⊆V := by intro x hx; obtain ⟨a,_,rfl⟩ := mem_map.mp hx; exact a.property
  refine ⟨S,subset,by simpa [S] using size,convexPosition_of_positive_turns S L (signedCoordinate col) (inj.mono subset) ?_⟩
  intro a ha b hb c hc ab bc
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hc
  have ex := positive_projection gp hd L i.property j.property k.property ab bc
  have out : 0<projectedTurn L (signedCoordinate (f i j k)) i j k := by
    unfold f
    split
    · rename_i h
      exact h.choose_spec
    · contradiction
  rwa [←agree i hi j hj k hk ab bc]

end
end ConvexHoles
