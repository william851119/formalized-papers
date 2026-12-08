import BoxDichotomy.LineBound
import BoxDichotomy.Incidence
namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {D P : Type*} [Fintype P] [Nonempty P] {V : P→Type*}

theorem edge_iff_bounds (B : Family D V) (v : ∀i,V i) :
    Edge B v ↔ ∀i j d,(B i (v i)).lo d≤(B j (v j)).hi d := by
  constructor
  · rintro ⟨x,h⟩ i j d; exact (h i d).1.trans (h j d).2
  · intro h
    let x (d : D) := univ.sup' univ_nonempty fun i=>(B i (v i)).lo d
    exact ⟨x,fun j d=>⟨le_sup' (fun i=>(B i (v i)).lo d) (mem_univ _),sup'_le _ _ fun i _=>h i j d⟩⟩

private theorem endpoint_gap (S : Finset ℝ) : ∃ δ : ℝ,0<δ ∧
    ∀ a∈S,∀ b∈S,a-δ≤b+δ ↔ a≤b := by
  classical
  let G := ((S×ˢS).filter fun z=>z.2<z.1).image (fun z=>z.1-z.2)
  have mg (a) (ha : a∈S) (b) (hb : b∈S) (lt : b<a) : a-b∈G :=
    mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,lt⟩,rfl⟩
  by_cases ne : G.Nonempty
  · let m := G.min' ne
    have pos : 0<m := by
      obtain ⟨p,h,e⟩ := mem_image.mp (min'_mem G ne)
      exact (sub_pos.mpr (mem_filter.mp h).2).trans_eq e
    refine ⟨m/3,by linarith,fun a ha b hb=>?_⟩
    constructor
    · intro h
      by_contra! bad
      have le : m≤a-b := min'_le G _ (mg a ha b hb bad)
      linarith
    · intro h; linarith
  · refine ⟨1,by norm_num,fun a ha b hb=>?_⟩
    have le : a≤b := le_of_not_gt (fun gt=>ne ⟨_,mg a ha b hb gt⟩)
    exact iff_of_true (by linarith) le

variable [Fintype D] [∀i,Fintype (V i)]

def expandBox (b : Box D) (δ : ℝ) (pos : 0≤δ) : Box D where
  lo d := b.lo d-δ
  hi d := b.hi d+δ
  valid d := by linarith [b.valid d]

/-- The last step in Appendix A: positive simultaneous thickening preserves every
transversal and turns even a point into a box of full direction. -/
theorem thicken_intervals (B : Family D V) :
    ∃δ : ℝ,∃ h : 0<δ,
      HasDirections (fun i v=>expandBox (B i v) δ h.le) (fun _=>univ) ∧
      ∀v,Edge (fun i w=>expandBox (B i w) δ h.le) v ↔ Edge B v := by
  classical
  let S := univ.biUnion fun i=>univ.biUnion fun u : V i=>univ.biUnion fun d : D=>{(B i u).lo d,(B i u).hi d}
  have lo (i : P) (u : V i) (d : D) : (B i u).lo d∈S :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨u,mem_univ _,mem_biUnion.mpr ⟨d,mem_univ _,mem_insert_self ..⟩⟩⟩
  have hi (i : P) (u : V i) (d : D) : (B i u).hi d∈S :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨u,mem_univ _,mem_biUnion.mpr ⟨d,mem_univ _,by simp⟩⟩⟩
  obtain ⟨δ,pos,gap⟩ := endpoint_gap S
  refine ⟨δ,pos,fun i v=>?_,fun v=>?_⟩
  · ext d
    simp only [Box.mem_directions,mem_univ,iff_true,expandBox]
    linarith [(B i v).valid d]
  · rw [edge_iff_bounds,edge_iff_bounds]
    exact forall_congr' fun i=>forall_congr' fun j=>forall_congr' fun d=>gap _ (lo ..) _ (hi ..)
/-- Replacing all intervals by sufficiently small positive thickenings preserves
the edge count and the forbidden-pattern condition for every labelled transversal. -/
theorem full_directions_bound {F : P→Finset D} {n : P→ℕ} {t : ℕ} :
    z F n t≤z (fun _ : P=>(univ : Finset D)) n t := by
  apply z_le
  intro B _ free
  obtain ⟨δ,pos,dir,edges⟩ := thicken_intervals B
  rw [←edgeCount_congr _ B edges]
  exact le_z _ dir ((free_congr _ B edges t).mpr free)

/-- The printed strict Lemma 4.7, via the all-segment extremum of Proposition A.3. -/
theorem lemma4_7 [Subsingleton D] [Nonempty D] {t : ℕ} (hd : 2≤Fintype.card P) (ht : 2≤t)
    (F : P→Finset D) (n : P→ℕ) (positive : ∀i,0<n i) :
    z F n t<4^(Fintype.card P-1)*g t n := by
  exact (full_directions_bound (F:=F) (n:=n) (t:=t)).trans_lt (theorem4_7_strict hd ht (fun _=>univ) n positive)
end
end BoxDichotomy
