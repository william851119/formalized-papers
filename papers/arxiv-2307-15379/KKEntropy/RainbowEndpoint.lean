import KKEntropy.RainbowSample
import KKEntropy.RainbowGibbs

namespace KKEntropy.Rainbow
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem oriented_pos {C : Coloring V} {c : Fin 3} {P : Law V}
    {act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card} {p : V×V}
    (hp : 0<(orientedLaw C c P act).mass p) : p.2∈neighbors C c p.1 ∧ 0<P.mass p.1 := by
  by_cases h : p.2∈neighbors C c p.1
  · refine ⟨h,?_⟩
    by_contra! neg
    have vanish := le_antisymm neg (P.nonneg p.1)
    simp only [orientedLaw,if_pos h,vanish,zero_div,lt_self_iff_false] at hp
  · simp only [orientedLaw,if_neg h,lt_self_iff_false] at hp

theorem edge_nats_le (C : Coloring V) (c : Fin 3) (P : Law V)
    (act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) :
    nats (edgeLaw C c P act)≤log (edges C c).card := by
  let L := edgeLaw C c P act
  have sub : support L⊆edges C c := by
    intro e he
    obtain ⟨p,rfl,pp⟩ := (push_mass_pos_iff ..).mp ((mem_support ..).mp he)
    have ⟨une,color⟩ := (mem_neighbors ..).mp (oriented_pos pp).1
    exact (mem_edges ..).mpr ⟨by simp [edgeOf,une.symm],color⟩
  exact (support_bound L).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty L)))
    (Nat.cast_le.mpr (card_le_card sub)))

theorem rootGivenEdge_le_two (C : Coloring V) (c : Fin 3) (P : Law V)
    (act : ∀ v, 0<P.mass v → 0<(neighbors C c v).card) :
    rootGivenEdge C c P act≤log 2 := by
  rw [rootGivenEdge_eq]
  let J := orientedLaw C c P act
  have b := given_le_fiber J edgeOf Prod.fst id (fun p _ => mem_insert_self ..)
  have terms (p : V×V) : J.mass p*log (edgeOf p).card=J.mass p*log 2 := by
    rcases (J.nonneg p).eq_or_lt with z|pos
    · simp [←z]
    · have ne := ((mem_neighbors ..).mp (oriented_pos pos).1).1
      simp [edgeOf,ne.symm]
  simp only [id_eq] at b
  simp_rw [terms] at b
  simpa only [←sum_mul,J.total,one_mul] using b

def neighborMean (C : Coloring V) (v : V) : ℝ :=
  (∑ u∈neighbors C 1 v,(rooted C u:ℝ))/(neighbors C 1 v).card

/-- Equation (3.7). On a green edge predict its root proportionally to the
two rooted triangle counts, then average over the uniform neighbor. -/
theorem equation3_7 (C : Coloring V) (ne : 0<(triangles C).card) :
    let P := rootLaw C ne
    let act := fun (v : V) (h : 0<P.mass v) => (root_neighbors h).1
    rootGivenEdge C 1 P act ≤ ∑ v,P.mass v*(log ((rooted C v:ℝ)+neighborMean C v)-log (rooted C v)) := by
  intro P act
  let J := orientedLaw C 1 P act
  let w (e : Finset V) (x : V) := if x∈e then (rooted C x:ℝ)/(∑ y∈e,(rooted C y:ℝ)) else 0
  have nn (e : Finset V) (x : V) : 0≤w e x := by dsimp [w]; split <;> positivity
  have norm (e : Finset V) : (∑ x,w e x)≤1 := by
    simp only [w,sum_ite_mem,univ_inter,←sum_div]
    exact div_self_le_one _
  have denom {p : V×V} (pp : 0<J.mass p) :
      ∑ y∈edgeOf p,(rooted C y:ℝ) = (rooted C p.1:ℝ)+rooted C p.2 := by
    have diff := ((mem_neighbors ..).mp (oriented_pos pp).1).1
    simp [edgeOf,diff.symm]
  have abs (p : V×V) (hp : 0<J.mass p) : 0<w (edgeOf p) p.1 := by
    have rpos : (0:ℝ)<rooted C p.1 := Nat.cast_pos.mpr (root_positive (oriented_pos hp).2)
    simp only [w,edgeOf,mem_insert_self,if_true]
    change 0<(rooted C p.1:ℝ)/(∑ y∈edgeOf p,(rooted C y:ℝ))
    rw [denom hp]
    positivity
  have gibbs := conditional_cross_entropy J edgeOf Prod.fst w nn norm abs
  rw [rootGivenEdge_eq]
  apply gibbs.trans
  let f (p : V×V) := log ((rooted C p.1:ℝ)+rooted C p.2)-log (rooted C p.1)
  have point (p : V×V) : -(J.mass p*log (w (edgeOf p) p.1))=J.mass p*f p := by
    rcases (J.nonneg p).eq_or_lt with z|pos
    · simp [←z]
    · have rp : (0:ℝ)<rooted C p.1 := Nat.cast_pos.mpr (root_positive (oriented_pos pos).2)
      have mem : p.1∈edgeOf p := mem_insert_self ..
      simp only [w,if_pos mem,denom pos,log_div rp.ne' (by positivity : (rooted C p.1:ℝ)+rooted C p.2≠0),f]
      ring
  rw [←sum_neg_distrib]
  simp_rw [point]
  rw [oriented_expect C 1 P act f]
  apply sum_le_sum
  intro v _
  rcases (P.nonneg v).eq_or_lt with z|pv
  · simp [←z]
  apply mul_le_mul_of_nonneg_left _ pv.le
  have rv : (0:ℝ)<rooted C v := Nat.cast_pos.mpr (root_positive pv)
  have gp : (0:ℝ)<(neighbors C 1 v).card := Nat.cast_pos.mpr (act v pv)
  have jens := log_average (card_pos.mp (act v pv)) (fun x => (rooted C v:ℝ)+rooted C x)
    (fun _ _ => by positivity)
  have avg : (∑ x∈neighbors C 1 v,((rooted C v:ℝ)+rooted C x))/(neighbors C 1 v).card =
      (rooted C v:ℝ)+neighborMean C v := by
    rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ gp.ne']
    rfl
  rw [avg] at jens
  dsimp only [f]
  rw [sum_sub_distrib,sub_div,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ gp.ne']
  linarith

end
end KKEntropy.Rainbow
