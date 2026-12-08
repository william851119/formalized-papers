import EvenDegeneracy.NextGeometry
import EvenDegeneracy.RawQueries

namespace EvenDegeneracy.UW.Prefix
open Finset Real Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

def queryError (extra : Bool) (P : Finset V) (p : ℝ) :=
  (Fintype.card ((F.grid extra).Index P):ℝ)*exp (-2*(F.grid extra).eta*pStar p)

def revealedLaw (extra : Bool) (A : Finset V) {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (v : F.raw extra A → Bit)
    (live : 0<prob (iidBits p hp hq (Pair V)) (fun x => inside (F.raw extra A) x=v)) :=
  condition (iidBits p hp hq (Pair V)) (fun x => inside (F.raw extra A) x=v) live

theorem row_law (extra : Bool) (A P : Finset V) (ha : Disjoint A F.W) (hd : Disjoint P F.W)
    {p : ℝ} (hp : 0≤p) (hq : p≤1) (small : F.queryError extra P p<1/2)
    (v : F.raw extra A → Bit) (live : 0<prob (iidBits p hp hq (Pair V)) (fun x => inside (F.raw extra A) x=v)) :
    let Q := F.revealedLaw extra A hp hq v live
    let bits := rowBits (F.fullRows extra A P)
    UniformBits (F.queryError extra P p) (push Q bits) ∧
      ∀ y, ∀ pos : 0<prob Q (fun x => bits x=y),
        Affected (2*F.queryError extra P p) Q (inside (F.outsideMask extra)) (fun x => bits x=y) pos := by
  obtain ⟨e,layer⟩ := F.transformed_rows extra A P hd
  have eq (j) : F.fullRows extra A P (e j) \ F.outsideMask extra =
      F.fullRows extra A P (e j) ∩ (F.grid extra).sigma := by ext i; simp [outsideMask]
  exact raw_query_law hp hq _ _ (F.raw_outside extra A ha) _ ⟨e,by simpa only [eq] using layer⟩ small v live

def pivotRow (P : Finset V) (u : P) : Unit ↪ (F.grid false).Index P :=
  ⟨fun _ => some (Sum.inl u), fun _ _ _ => Subsingleton.elim ..⟩

/-- Claim 4.8 at a successful prefix. The parity in the next U-round is
approximately fair after fixing all previously observed parities and edges. -/
theorem next_pivot (A P : Finset V) (ha : Disjoint A F.W) (hd : Disjoint P F.W) (u : P)
    (outsideA : u.val∉A) (fresh : u.val∉F.targets)
    {p : ℝ} (hp : 0≤p) (hq : p≤1) (small : F.queryError false P p<1/2)
    (v : F.raw false A → Bit) (live : 0<prob (iidBits p hp hq (Pair V)) (fun x => inside (F.raw false A) x=v))
    (old : oldRows (F.pivotRow P u) → Bit)
    (pos : 0<prob (F.revealedLaw false A hp hq v live)
      (fun x => inside (oldRows (F.pivotRow P u)) (rowBits (F.fullRows false A P) x)=old)) :
    let L := condition (F.revealedLaw false A hp hq v live)
      (fun x => inside (oldRows (F.pivotRow P u)) (rowBits (F.fullRows false A P) x)=old) pos
    ∀ d, prob L (fun x => edgeParity (decode x) (star u.val F.left)=d) ≤ (1-2*F.queryError false P p)⁻¹/2 := by
  let j := F.pivotRow P u
  let f : Unit ↪ {i // i∉oldRows j} := ⟨fun t => ⟨j t,fresh_out j t⟩,fun _ _ _ => Subsingleton.elim ..⟩
  have row (x : Pair V → Bit) : rowBits (F.fullRows false A P) x (j ())=edgeParity (decode x) (star u.val F.left) := by
    change (∑e∈star u.val (F.principalLive A u.val),x e)=_
    rw [F.next_principal A outsideA fresh]
    exact sum_congr rfl (fun e _ => (congrFun ((edgeCoordinates V).left_inv x) e).symm)
  have law := (F.row_law false A P ha hd hp hq small v live).1
  have uniform := conditional_fresh_vector small _ _ law _ old pos f
  dsimp only
  intro d
  have bound := (uniform (fun _ => d)).2
  rw [prob_push] at bound
  have eq : (fun x => (fun t : Unit => rowBits (F.fullRows false A P) x (j t))=(fun _ => d)) =
      (fun x => edgeParity (decode x) (star u.val F.left)=d) := by
    funext x
    exact propext ⟨fun h => (row x).symm.trans (congrFun h ()),
      fun h => funext (fun t => by cases t; exact (row x).trans h)⟩
  simpa only [f,Function.Embedding.coeFn_mk,eq,Fintype.card_unit,pow_one] using bound

/-- Claims 4.9–4.10 on the odd-pivot branch. The new block may include
every still-living candidate visited by the removal procedure. -/
theorem next_helper (A P : Finset V) (ha : Disjoint A F.W) (hd : Disjoint P F.W) (u : V)
    (off : u∉F.W) (alive : u∈F.left) {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (small : F.queryError true P p<1/2)
    (v : F.raw true A → Bit) (live : 0<prob (iidBits p hp hq (Pair V)) (fun x => inside (F.raw true A) x=v))
    (old : oldRows (F.visitRows P) → Bit)
    (pos : 0<prob (F.revealedLaw true A hp hq v live)
      (fun x => inside (oldRows (F.visitRows P)) (rowBits (F.fullRows true A P) x)=old)) :
    let L := condition (F.revealedLaw true A hp hq v live)
      (fun x => inside (oldRows (F.visitRows P)) (rowBits (F.fullRows true A P) x)=old) pos
    prob L (fun x => (round (decode x) F.B F.hs F.left F.order.length u).move=.failed) ≤
      ((1-2*F.queryError true P p)⁻¹*(1-2*F.queryError true P p)⁻¹)*(1-p/2)^F.current.card := by
  obtain ⟨unif,aff⟩ := F.row_law true A P ha hd hp hq small v live
  have h := raw_helper_bound hp hq small _ _ v live _ (F.visitRows P) (F.testEdges u off)
    (F.test_available u off) (F.test_unseen A ha u off alive) old unif aff pos
  apply (prob_mono _ _ _ ?_).trans (by simpa only [revealedLaw,Fintype.card_coe] using h)
  intro x fails w
  by_contra! good
  have par := F.row_current A P x w
  have even : Even (neighborCount (decode x) F.left w.val) := by
    rw [even_iff_two_dvd,←ZMod.natCast_eq_zero_iff,←edgeParity_star]
    exact (sum_congr rfl (fun e _ => congrFun ((edgeCoordinates V).left_inv x) e)).trans (par.symm.trans good.1)
  have one : x (F.testEdges u off w)=1 := (bit_cases _).resolve_left good.2
  have adj : (decode x).Adj u w.val := (decode_edge x (F.testEdges u off w)).2 one
  have member : w.val∈blockAt F.B F.hs F.order.length∩F.left := F.current_candidates ▸
    (show w.val∈F.candidateBlock F.order.length from w.property)
  exact ((round_failed_iff ..).mp fails).2 ⟨w.val,mem_filter.mpr ⟨member,adj,even⟩⟩

end
end EvenDegeneracy.UW.Prefix
