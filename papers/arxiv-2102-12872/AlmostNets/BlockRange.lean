import AlmostNets.TargetFibers
import AlmostNets.HighSampling
import AlmostNets.CoprimeChoice

namespace AlmostNets
open Finset Polynomial
open scoped Classical
noncomputable section
variable {q d t n : ℕ} [Fact q.Prime]

/-- Display (2), with its signed lower endpoint also at shallow levels. -/
theorem boxType_degree_bounds (p : Fin d → Radix q t) (hp : CoprimeRadices p)
    (B : BasicBox q d) (hd : 0<d) (ht : 0<t) (level : B.level=n) :
    (n:ℤ)-(d*t:ℕ)+1 ≤ ((boxType p hp B n).2.natDegree:ℤ) ∧
      ((boxType p hp B n).2.natDegree:ℤ) ≤ n := by
  rw [(boxType_second p hp B ht hd level).2]
  change (n:ℤ)-(d*t:ℕ)+1 ≤ ((modulus p (B.whole t)).natDegree:ℤ) ∧ _
  change _ ∧ ((modulus p (B.whole t)).natDegree:ℤ)≤n
  rw [modulus_natDegree]
  have b := B.coarseLevel_bounds ht
  rw [level] at b
  have eq : d*(t-1)+d=d*t := by
    rw [← Nat.mul_succ]
    exact congrArg (d*·) (by omega)
  omega

/-- At a shallow level neither coefficient truncation removes a term. -/
theorem shallow_box_target (p : Fin d → Radix q t) (hp : CoprimeRadices p)
    (B : BasicBox q d) (small : n<d*t) :
    boxTarget p hp B n = (boundedPolys q (n+d*t)).filter (fun f => radicalPoint p f∈B.carrier) := by
  have kept (a : Poly q) : highPart 0 a=a := by ext i; simp [highPart_coeff]
  have identity : boxType p hp B n=(goodA p hp B,goodD p B) := by
    simp [boxType,truncatedType,Nat.sub_eq_zero_of_le small.le,
      Nat.sub_eq_zero_of_le (show n+1≤3*(d*t) by omega),kept]
  ext y
  change (y∈(boundedPolys q (n+d*t)).filter (fun z => ∃ g, accepts p (boxDescriptor p hp B) g ∧
    z=(boxType p hp B n).1+g*(boxType p hp B n).2)) ↔ _
  rw [identity]
  simp only [mem_filter, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (boxDescriptor_spec p hp B g).mpr hg
  · intro hy
    have addr := ((mem_box_iff_digits p B y).mp hy).1
    obtain ⟨g,hg⟩ := (canonical_preimage p _ hp _ _).mp addr
    change y=goodA p hp B+g*goodD p B at hg
    exact ⟨g,(boxDescriptor_spec p hp B g).mp (hg ▸ hy),hg⟩

/-- An actual box target at n<dt has hit probability q^(-n). -/
theorem shallow_hit_probability (p : Fin d → Radix q t) (hp : CoprimeRadices p)
    (ht : 0<t) (B : BasicBox q d) (level : B.level=n) (small : n<d*t) :
    let V := boundedPolys q (n+d*t)
    let E := centerEvent V (boundedPolys q (n-d*t)) (boxTarget p hp B n)
    E.card=q^(d*t) ∧ E.card*q^n=V.card := by
  have singleton : boundedPolys q (n-d*t)={0} := by
    rw [Nat.sub_eq_zero_of_le small.le]
    ext f
    simp [mem_boundedPolys]
  have centers (Y : Finset (Poly q)) : blockCenters {0} Y=Y := by
    ext f
    simp [center_iff]
  have count := good_box_count p hp ht n B level
  dsimp only
  rw [singleton,shallow_box_target p hp B small]
  have eq : centerEvent (boundedPolys q (n + d*t)) {0}
      ((boundedPolys q (n+d*t)).filter (fun f => radicalPoint p f∈B.carrier)) =
      univ.filter (fun f : ↥(boundedPolys q (n+d*t)) => radicalPoint p f.val∈B.carrier) := by
    ext f
    simp [centerEvent, centers]
  rw [eq,← Fintype.card_subtype,count,boundedPolys_card,←pow_add,Nat.add_comm (d*t) n]
  exact ⟨rfl,rfl⟩

/-- For every actual good box the intersection size is Bernoulli, with success
probability q^(-min(n,dt)). The two ranges agree at n=dt. -/
theorem good_box_hit_probability (p : Fin d → Radix q t) (hp : CoprimeRadices p)
    (ht : 0<t) (hd : 0<d) (B : BasicBox q d) (level : B.level=n) :
    let Y := boxTarget p hp B n
    let L := boundedPolys q (n-d*t)
    let V := boundedPolys q (n+d*t)
    let E := centerEvent V L Y
    (∀ h : ↥V, (blockHits L Y h.val).card=if h∈E then 1 else 0) ∧
      E.card*q^(min n (d*t))=V.card := by
  dsimp only
  let T := boxType p hp B n
  let Y := boxTarget p hp B n
  have data := boxType_second p hp B ht hd level
  have deg : n-d*t≤T.2.natDegree := data.2.symm ▸ (box_degrees p hp B ht level).2.2
  have form : ∀ y∈Y, ∃ g,y=T.1+g*T.2 := by
    intro y hy
    obtain ⟨g,_,eq⟩ := (mem_filter.mp hy).2
    exact ⟨g,eq⟩
  by_cases range : d*t≤n
  · have m := claim_five range Y (Finset.filter_subset ..) (boxTarget_card_all p hp B ht hd level)
      ⟨T.1,T.2,data.1,deg,form⟩
    exact ⟨m.1,by simpa only [min_eq_right range] using m.2.2⟩
  · have hcount := shallow_hit_probability p hp ht B level (by omega)
    refine ⟨?_,by simpa only [min_eq_left (le_of_not_ge range)] using hcount.2⟩
    intro h
    have hblock := (block_centers_count (boundedPolys q (n-d*t)) Y
      (polynomial_blocks_separate T.1 T.2 data.1 deg _ _ (fun x hx => mem_boundedPolys.mp hx) form)).1 h.val
    by_cases hmem : h.val∈blockCenters (boundedPolys q (n-d*t)) Y <;>
      simpa [centerEvent,Y,hmem] using hblock

def unrestrictedBlockProbability : Prop :=
  ∀ (q d n : ℕ) [Fact q.Prime], 2≤d → 0<n →
  ∀ (p : Fin d → Radix q (radixDegree q d)) (hp : CoprimeRadices p),
    Function.Injective (fun i => (p i).polynomial) →
    (∀ i, (p i).polynomial.Monic ∧ Irreducible (p i).polynomial) → ∀ B : BasicBox q d,
    B.level=n →
    let K := d*radixDegree q d
    let V := boundedPolys q (n+K)
    (centerEvent V (boundedPolys q (n-K)) (boxTarget p hp B n)).card*q^K=V.card

private theorem source_radices_two :
    ∃ p : Fin 2 → Radix 2 (radixDegree 2 2), CoprimeRadices p ∧
    Function.Injective (fun i => (p i).polynomial) ∧
    ∀ i, (p i).polynomial.Monic ∧ Irreducible (p i).polynomial := by
  let t := radixDegree 2 2
  have ht : 3≤t := (radix_degree_bounds 2 2 (by decide) (by decide)).1
  obtain ⟨f,spec⟩ := exists_coordinate_radices 2 2 (by decide)
  let p (i : Fin 2) : Radix 2 t := ⟨f i,(spec i).1.ne_zero,(spec i).2.2,by omega⟩
  have hp : CoprimeRadices p := by
    intro i j neq
    apply ((spec i).2.1.isCoprime_or_dvd (f j)).resolve_right
    intro div
    exact neq (f.injective (eq_of_monic_of_associated (spec i).1 (spec j).1
      ((spec i).2.1.associated_of_dvd (spec j).2.1 div)))
  exact ⟨p,hp,f.injective,fun i => ⟨(spec i).1,(spec i).2.1⟩⟩

/-- The printed probability at level one contradicts its actual value in base two. -/
theorem refute_unrestrictedBlockProbability : ¬unrestrictedBlockProbability := by
  intro h
  let t := radixDegree 2 2
  have ht : 3≤t := (radix_degree_bounds 2 2 (by decide) (by decide)).1
  let B : BasicBox 2 2 := ⟨fun i => if i=0 then 1 else 0,fun _ => 0⟩
  have level : B.level=1 := by decide
  obtain ⟨p,hp,inj,spec⟩ := source_radices_two
  have prob := h 2 2 1 (by decide) (by decide) p hp inj spec B level
  have ⟨hc,good⟩ := shallow_hit_probability p hp (by omega : 0<t) B level (by omega : 1<2*t)
  change (centerEvent _ _ _).card * 2^(2*t)=_ at prob
  rw [hc] at prob good
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (prob.trans good.symm)
  have lt : (2:ℕ)^1<2^(2*t) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- The actual radical-inverse image of one translated polynomial block. -/
def radixBlock (p : Fin d → Radix q t) (hd : 0<d) (n : ℕ) (h : Poly q) : Finset (Point d) :=
  (boundedPolys q (n-d*t)).map
    ⟨fun u => radicalPoint p (h+u),fun _ _ e => add_left_cancel (radicalPoint_injective p hd e)⟩

theorem radixBlock_exact (p : Fin d → Radix q t) (hp : CoprimeRadices p) (hd : 0<d)
    (ht : 0<t) (n : ℕ) (h : Poly q) : (∃ k, IsAlmostNet q k ((q:ℝ)^(d*t)) 0 (radixBlock p hd n h)) ↔
      2*(d*t)≤n := by
  let K := d*t
  have qlarge : 1<(q:ℝ) := by exact_mod_cast (Fact.out (p:=q.Prime)).one_lt
  have size : (radixBlock p hd n h).card=q^(n-K) := by simp [radixBlock,K,boundedPolys_card]
  constructor
  · rintro ⟨k,net⟩
    have card := net.size
    rw [size,Nat.cast_pow,←pow_add] at card
    have eq := pow_right_injective₀ (zero_lt_one.trans qlarge) qlarge.ne' card
    have kp : 0<K := Nat.mul_pos hd ht
    change n-K=k+K at eq
    change 2*K≤n
    omega
  · intro high
    refine ⟨n-2*K,(exact_net_iff ..).2 ⟨?_,?_,?_⟩⟩
    · intro x hx
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact (radicalPoint_mem p (h+u)).closed
    · rw [size,Nat.cast_pow,←pow_add]
      congr 1
      change n-K=n-2*K+K
      omega
    · intro B level
      have count := coarse_box_count p hp ht high B level h
      have occupancy : B.count (radixBlock p hd n h)=q^K := by
        rw [BasicBox.count,radixBlock,Finset.filter_map,Finset.card_map]
        let V := boundedPolys q (n-d*t)
        let S := V.filter (fun x => radicalPoint p (h+x)∈B.carrier)
        let e : ↥S ≃ {u : ↥V // radicalPoint p (h+u)∈B.carrier} := {
          toFun x := ⟨⟨x.val,(mem_filter.mp x.property).1⟩,(mem_filter.mp x.property).2⟩
          invFun x := ⟨x.val.val,mem_filter.mpr ⟨x.val.property,x.property⟩⟩
          left_inv _ := rfl
          right_inv _ := rfl }
        exact ((Fintype.card_coe S).symm.trans (Fintype.card_congr e)).trans count
      exact_mod_cast occupancy

def unrestrictedExactBlock : Prop :=
  ∀ (q d n : ℕ) [Fact q.Prime] (hd : 2≤d), 0<n →
    ∀ p : Fin d → Radix q (radixDegree q d), CoprimeRadices p →
      Function.Injective (fun i => (p i).polynomial) →
      (∀ i, (p i).polynomial.Monic ∧ Irreducible (p i).polynomial) →
      ∀ h : Poly q, ∃ k, IsAlmostNet q k ((q:ℝ)^(d*radixDegree q d)) 0 (radixBlock p (by omega) n h)

theorem refute_unrestrictedExactBlock : ¬ unrestrictedExactBlock := by
  intro h
  obtain ⟨p,hp,inj,spec⟩ := source_radices_two
  have ht := (radix_degree_bounds 2 2 (by decide) (by decide)).1
  have net := h 2 2 1 (by decide) (by decide) p hp inj spec 0
  have := (radixBlock_exact p hp (by decide) (by omega) 1 0).mp net
  omega

end
end AlmostNets
