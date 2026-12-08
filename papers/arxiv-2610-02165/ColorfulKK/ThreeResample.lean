import ColorfulKK.SixSupports
import ColorfulKK.TriangleMixtures

namespace ColorfulKK.ThreeColors
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V 3)
abbrev Ω := G.Sample 3

theorem prev_ne_next (i : Fin 3) : prev i≠next i := by fin_cases i <;> decide
theorem prev_ne_self (i : Fin 3) : prev i≠i := by fin_cases i <;> decide
theorem next_ne_self (i : Fin 3) : next i≠i := by fin_cases i <;> decide
@[simp] theorem next_prev (i : Fin 3) : next (prev i)=i := by fin_cases i <;> rfl
@[simp] theorem prev_next (i : Fin 3) : prev (next i)=i := by fin_cases i <;> rfl
@[simp] theorem next_next (i : Fin 3) : next (next i)=prev i := by fin_cases i <;> rfl
@[simp] theorem prev_prev (i : Fin 3) : prev (prev i)=next i := by fin_cases i <;> rfl

def base (a : Ω G) (i : Fin 3) := G.edgeColor (next i) (prev i) a
def other (i : Fin 3) := G.pair (prev i) (next i)
def detail (i : Fin 3) (a : Ω G) := G.edgeColor (prev i) i a
def look (i : Fin 3) (a : Ω G) := (other G i a,detail G i a)
def firstLaw (P : Law (Ω G)) (i : Fin 3) := resample P (look G i) (G.vertex i)

omit [DecidableEq V] in
theorem base_present (a : Ω G) (i : Fin 3) : (base G a i).isSome=true :=
  G.colored a (prev_ne_next i).symm

omit [DecidableEq V] in
theorem base_injective (a : Ω G) : Function.Injective (base G a) := by
  have ne01 : base G a 0≠base G a 1 := by
    change G.edgeColor 1 2 a≠G.edgeColor 2 0 a
    rw [G.edgeColor_comm 1 2]
    exact G.proper_at a (by decide) (by decide) (by decide)
  have ne02 : base G a 0≠base G a 2 := by
    change G.edgeColor 1 2 a≠G.edgeColor 0 1 a
    rw [G.edgeColor_comm 0 1]
    exact G.proper_at a (by decide) (by decide) (by decide)
  have ne12 : base G a 1≠base G a 2 := by
    change G.edgeColor 2 0 a≠G.edgeColor 0 1 a
    rw [G.edgeColor_comm 2 0]
    exact G.proper_at a (by decide) (by decide) (by decide)
  intro i j e
  fin_cases i <;> fin_cases j <;> grind

omit [DecidableEq V] in
theorem first_colors (i : Fin 3) (a x : Ω G) (eq : look G i a=look G i x) :
    G.color (G.vertex i x) (G.vertex (next i) a)=base G a (prev i) ∧
    G.color (G.vertex i x) (G.vertex (prev i) a)=base G a (next i) := by
  have view : other G i a=other G i x := congrArg Prod.fst eq
  have p : G.vertex (prev i) a=G.vertex (prev i) x := congrArg Prod.fst view
  have n : G.vertex (next i) a=G.vertex (next i) x := congrArg Prod.snd view
  have ci : base G a i=base G x i := by simp only [base,Graph.edgeColor,n,p]
  have cn : base G a (next i)=base G x (next i) := by
    simpa only [base,next_next,prev_next,detail] using (show detail G i a=detail G i x from congrArg Prod.snd eq)
  have someIndex : ∃j,base G x (prev i)=base G a j := by
    rcases color_cases _ (base_present G a) (base_injective G a) (base_present G x (prev i)) with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨j,hj⟩ := someIndex
  have jni : j≠i := by rintro rfl; exact prev_ne_self _ (base_injective G x (hj.trans ci))
  have jnn : j≠next i := by intro e; subst j; exact prev_ne_next _ (base_injective G x (hj.trans cn))
  have jp : j=prev i := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  subst j
  constructor
  · simpa only [base,next_prev,prev_prev,Graph.edgeColor,n] using hj
  · simpa only [base,next_next,prev_next,Graph.edgeColor,p,G.symm (G.vertex i x) (G.vertex (prev i) x)]
      using cn.symm

theorem first_pair (P : Law (Ω G)) (i : Fin 3) :
    push (firstLaw G P i) (fun z=>(G.vertex (prev i) z.1,z.2))=push P (G.pair (prev i) i) := by
  have eq := congrArg (fun L=>push L (fun z : ((V×V)×Palette)×V=>(z.1.1.1,z.2)))
    (resample_pair P (look G i) (G.vertex i))
  change _=push P (fun a=>(G.vertex (prev i) a,G.vertex i a))
  simpa only [push_comp,Function.comp_def,look,other,Graph.pair,firstLaw] using eq

omit [DecidableEq V] in
theorem joint_distinguishes (i : Fin 3) :
    Function.Injective (fun a : Ω G=>(G.pair (prev i) i a,G.vertex (next i) a)) := by
  intro x y eq
  have e := congrArg Prod.fst eq
  have p := congrArg Prod.fst e
  have j := congrArg Prod.snd e
  have n := congrArg Prod.snd eq
  apply Ordered.tuple_distinguishes
  funext v
  fin_cases i <;> fin_cases v <;> first | exact p | exact j | exact n

theorem first_entropy (P : Law (Ω G)) (sym : G.Symmetric P) (i : Fin 3) :
    nats P+Triangle.h3 G P-log 2≤nats (firstLaw G P i) := by
  have inj : Function.Injective (fun a : Ω G=>(look G i a,G.vertex i a)) := by
    intro a b h
    have e : other G i a=other G i b := congrArg Prod.fst (show look G i a=look G i b from congrArg Prod.fst h)
    have hi : G.vertex i a=G.vertex i b := congrArg Prod.snd h
    apply joint_distinguishes G i
    exact Prod.ext (Prod.ext (show G.vertex (prev i) a=G.vertex (prev i) b from congrArg Prod.fst e) hi)
      (show G.vertex (next i) a=G.vertex (next i) b from congrArg Prod.snd e)
  have cap : given P (detail G i) (other G i)≤log 2 := by
    apply given_le_log_fiber_size P (other G i) (detail G i) (Triangle.available G) 2
    · intro a _
      exact mem_erase.mpr ⟨G.proper_at a (prev_ne_self i) (prev_ne_next i) (next_ne_self i).symm,
        by have h := G.colored a (prev_ne_self i); cases eq : detail G i a <;> simp_all [detail,Graph.edgeColor]⟩
    · intro a _
      exact (Triangle.available_size G a (prev i) (next i) (prev_ne_next i)).le
  have ent := resample_entropy P (look G i) (G.vertex i)
  rw [given,nats_push_inj _ _ inj] at ent
  have pair := G.pair_symmetric sym (prev_ne_next i) (by decide : (0:Fin 3)≠1)
  change nats (push P (look G i))-nats (push P (G.pair (prev i) (next i)))≤_ at cap
  rw [pair] at cap
  rw [Triangle.h3,Triangle.given_rest]
  change _+(nats P-nats (push P (G.pair 0 1)))-_≤nats (resample P (look G i) (G.vertex i))
  linarith

end
end ColorfulKK.ThreeColors
