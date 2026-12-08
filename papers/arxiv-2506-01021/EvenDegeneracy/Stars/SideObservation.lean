import EvenDegeneracy.Stars.Conditional

namespace EvenDegeneracy.Stars.Side
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ} (D : Side V s N) (η : ℕ)

def firstRows : D.early η ⊕ D.leftOutside η → Finset (Pair V) :=
  Sum.elim (fun v=>D.q₁ η v.val) (fun v=>D.pRow η v.val)
def secondRows : D.late η ⊕ D.rightOutside η → Finset (Pair V) :=
  Sum.elim (fun v=>D.q₂ η v.val) (fun v=>D.q₀ η v.val)

def baseInfo (x : Pair V→Bit) := (inside (D.unobserved η)ᶜ x,
  (fun a : D.exposed η=>parity x (star a.val D.kept)), parity x (internal D.kept))
def middleInfo (x : Pair V→Bit) := (D.baseInfo η x,fullRows (D.secondRows η) x)
def finalInfo (x : Pair V→Bit) := (D.middleInfo η x,fullRows (D.firstRows η) x)
def rawInfo (x : Pair V→Bit) := (D.baseInfo η x,principalQueries x,D.auxiliaryQueries x)

def residualGraph (x : Pair V→Bit) := inside (internal D.kept) x

/-- The full history and the four reduced parity families describe the same
conditional law once the base information is included. -/
theorem raw_iff (sep : 2*η≤N) (sn : s≤N) (x y : Pair V→Bit) :
    D.rawInfo η x = D.rawInfo η y ↔ D.finalInfo η x = D.finalInfo η y := by
  simp only [rawInfo,finalInfo,middleInfo,Prod.mk.injEq]
  by_cases base : D.baseInfo η x=D.baseInfo η y
  · have parts := Prod.mk.inj base
    have obs : ∀e,e∉D.unobserved η → x e=y e :=
      fun e h=>congrFun parts.1 ⟨e,mem_compl.mpr h⟩
    have deg : ∀v∈D.exposed η, parity x (star v D.kept)=parity y (star v D.kept) :=
      fun v h=>congrFun (Prod.mk.inj parts.2).1 ⟨v,h⟩
    have eq := D.claim5_15 η sep sn obs deg
    have first : fullRows (D.firstRows η) x=fullRows (D.firstRows η) y ↔
        D.earlyReduced η x=D.earlyReduced η y ∧ D.principalReduced η x=D.principalReduced η y := by
      constructor
      · exact fun h=>⟨funext fun v=>congrFun h (.inl v),funext fun v=>congrFun h (.inr v)⟩
      · rintro ⟨l,r⟩; funext i; cases i with
        | inl v => exact congrFun l v
        | inr v => exact congrFun r v
    have second : fullRows (D.secondRows η) x=fullRows (D.secondRows η) y ↔
        D.lateReduced η x=D.lateReduced η y ∧ D.rightReduced η x=D.rightReduced η y := by
      constructor
      · exact fun h=>⟨funext fun v=>congrFun h (.inl v),funext fun v=>congrFun h (.inr v)⟩
      · rintro ⟨l,r⟩; funext i; cases i with
        | inl v => exact congrFun l v
        | inr v => exact congrFun r v
    rw [first,second]
    tauto
  · simp [base]

theorem internal_mono {A B : Finset V} (sub : A⊆B) : internal A ⊆ internal B := by
  intro e he
  obtain ⟨h,k⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨sub h,sub k⟩

theorem star_inside {v : V} {S T : Finset V} (hv : v∈T) (sub : S⊆T) :
    star v S ⊆ internal T := by
  intro e he
  rcases mem_row.mp he with ⟨eq,inc⟩|⟨eq,inc⟩
  · exact mem_edges.mpr ⟨eq ▸ hv,sub inc⟩
  · exact mem_edges.mpr ⟨sub inc,eq ▸ hv⟩

theorem residual_disjoint (sep : 2*η≤N) :
    Disjoint (D.sigma1 η) (internal (D.kept∪D.late η)) ∧ Disjoint (D.sigma2 η) (internal D.kept) := by
  have early : ∀v∈D.early η,v∉D.kept∪D.late η :=
    fun _ h mem=> (mem_union.mp mem).elim (D.early_not_kept h) (D.early_not_late sep h)
  have late : ∀v∈D.late η,v∉D.kept := fun _ h=>D.late_not_kept h
  simp only [disjoint_left,sigma1,sigma2,cross,internal,mem_edges]
  grind

theorem base_outside {T : Finset (Pair V)} (su : T⊆D.unobserved η) (ds : Disjoint T (internal D.kept))
    (x y : Pair V→Bit) (eq : outside T x=outside T y) : D.baseInfo η x=D.baseInfo η y := by
  have agree (e : Pair V) (h : e∉T) : x e=y e := congrFun eq ⟨e,h⟩
  have same {S : Finset (Pair V)} (sub : S⊆internal D.kept) : parity x S=parity y S :=
    sum_congr rfl fun e he=>agree e (fun t=>disjoint_left.mp ds t (sub he))
  refine Prod.ext (funext fun e=>agree e (fun h=>(mem_compl.mp e.prop) (su h))) (Prod.ext ?_ (same (Subset.refl _)))
  funext a
  exact same (star_inside (mem_inter.mp a.prop).1 (Subset.refl _))

theorem sigma1_sub : D.sigma1 η⊆D.unobserved η := fun _ h=>mem_union_left _ (mem_union_right _ h)
theorem sigma2_sub : D.sigma2 η⊆D.unobserved η := subset_union_right

theorem middle_outside (sep : 2*η≤N) (x y : Pair V→Bit)
    (eq : outside (D.sigma1 η) x=outside (D.sigma1 η) y) : D.middleInfo η x=D.middleInfo η y := by
  have ds := (D.residual_disjoint η sep).1
  have core := internal_mono (subset_union_left (s₂:=D.late η) (s₁:=D.kept))
  refine Prod.ext (D.base_outside η (D.sigma1_sub η) (ds.mono_right core) x y eq) ?_
  funext j
  have sub : D.secondRows η j ⊆ internal (D.kept∪D.late η) := by
    cases j with
    | inl v => exact star_inside (mem_union_right _ v.prop) (fun _ h=>mem_union_left _ (mem_sdiff.mp h).1)
    | inr v => exact star_inside (mem_union_left _ (mem_sdiff.mp v.prop).1) (Subset.refl _)
  exact sum_congr rfl fun e h=>congrFun eq ⟨e,fun t=>disjoint_left.mp ds t (sub h)⟩

theorem residual_outside {T : Finset (Pair V)} (ds : Disjoint T (internal D.kept))
    (x y : Pair V→Bit) (eq : outside T x=outside T y) : D.residualGraph x=D.residualGraph y :=
  funext fun e=>congrFun eq ⟨e,fun h=>disjoint_left.mp ds h e.prop⟩

theorem known_second (x y : Pair V→Bit) (h : D.baseInfo η x=D.baseInfo η y) :
    (∑j,fullRows (D.secondRows η) x j) = ∑j,fullRows (D.secondRows η) y j := by
  have deg := (Prod.mk.inj (Prod.mk.inj h).2).1
  have expand (z : Pair V→Bit) : (∑j,fullRows (D.secondRows η) z j) =
      (∑v,D.rightReduced η z v)+(∑v,D.lateReduced η z v) := by rw [Fintype.sum_sum_type]; exact add_comm ..
  rw [expand,expand,(D.observation5_19 η x).1,(D.observation5_19 η y).1,
      (D.observation5_19 η x).2,(D.observation5_19 η y).2]
  exact sum_congr rfl (fun a ha=>congrFun deg ⟨a,ha⟩)

theorem known_first (sep : 2*η≤N) (x y : Pair V→Bit) (h : D.middleInfo η x=D.middleInfo η y) :
    (∑j,fullRows (D.firstRows η) x j) = ∑j,fullRows (D.firstRows η) y j := by
  obtain ⟨base,both⟩ := Prod.mk.inj h
  have edges := (Prod.mk.inj base).1
  have total := (Prod.mk.inj (Prod.mk.inj base).2).2
  have late : D.lateReduced η x=D.lateReduced η y := funext fun v=>congrFun both (.inl v)
  have exposed : parity x (internal (D.exposed η)) = parity y (internal (D.exposed η)) := by
    apply sum_congr rfl
    intro e he
    obtain ⟨a,b⟩ := mem_edges.mp he
    have ak := (mem_inter.mp a).1
    have bk := (mem_inter.mp b).1
    have dis : e∉D.unobserved η := by
      rw [D.unobserved_eq,mem_edges,unknown]
      have early : ∀v∈D.kept,v∉D.early η := fun _ k h=>D.early_not_kept h k
      have l : ∀v∈D.kept,v∉D.late η := fun _ k h=>D.late_not_kept h k
      grind
    exact congrFun edges ⟨e,mem_compl.mpr dis⟩
  have expand (z : Pair V→Bit) : (∑j,fullRows (D.firstRows η) z j) =
      (∑v,D.principalReduced η z v)+(∑v,D.earlyReduced η z v) := by rw [Fintype.sum_sum_type]; exact add_comm ..
  rw [expand,expand,(D.observation5_17 η x sep).1,(D.observation5_17 η y sep).1,
      (D.observation5_17 η x sep).2,(D.observation5_17 η y sep).2,exposed,late]
  exact congrArg (fun v=>v-parity y (internal (D.exposed η)) + ∑z,D.lateReduced η y z) total

end
end EvenDegeneracy.Stars.Side
