import EvenDegeneracy.Random.Product
import EvenDegeneracy.Random.Events

namespace BrownErdosSos
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def mean {Ω : Type*} [Fintype Ω] (P : Law Ω) (f : Ω→ℝ) := ∑x,P.mass x*f x

/-- A function of a finite collection of coordinates is determined by
its restriction to that collection. -/
def DependsOn (S : Finset I) (f : (I→Bit)→ℝ) :=
  ∀ x y,(∀i∈S,x i=y i)→f x=f y

omit [Fintype I] [DecidableEq I] in
theorem depends_center (S : Finset I) {f : (I→Bit)→ℝ} (locality : DependsOn S f) (c : ℝ) :
    DependsOn S (fun x=>f x-c) := fun x y h=>congrArg (·-c) (locality x y h)

theorem mean_const {Ω : Type*} [Fintype Ω] (P : Law Ω) (c : ℝ) : mean P (fun _=>c)=c := by
  simp [mean,←sum_mul,P.total]

theorem mean_center {Ω : Type*} [Fintype Ω] (P : Law Ω) (f : Ω→ℝ) :
    mean P (fun x=>f x-mean P f)=0 := by
  simp only [mean,mul_sub,sum_sub_distrib,←sum_mul,P.total,one_mul,sub_self]

theorem mean_independent (p : ℝ) (hp : 0≤p) (hq : p≤1)
    {S T : Finset I} (apart : Disjoint S T) {f g : (I→Bit)→ℝ}
    (localF : DependsOn S f) (localG : DependsOn T g) :
    mean (iidBits p hp hq I) (fun x=>f x*g x)=
      mean (iidBits p hp hq I) f * mean (iidBits p hp hq I) g := by
  let Y := ↥S → Bit
  let Z := {i : I // i∉S}→Bit
  let F (u : Y) := f (merge S u (fun _=>0))
  let G (v : Z) := g (merge S (fun _=>0) v)
  have readF (u : Y) (v : Z) : f (merge S u v)=F u := by
    exact localF _ _ (fun i hi=>by simp [merge,hi])
  have readG (u : Y) (v : Z) : g (merge S u v)=G v := by
    apply localG
    intro i hi
    have outside : i∉S := fun h=>disjoint_left.mp apart h hi
    simp [merge,outside]
  let P := iidBits p hp hq (↥S)
  let Q := iidBits p hp hq {i : I // i∉S}
  have first : mean (iidBits p hp hq I) f=mean P F := by
    rw [mean,iid_split p hp hq S]
    simp only [readF,←sum_mul]
    change (∑i,Q.mass i)*mean P F=_
    rw [Q.total,one_mul]
  have second : mean (iidBits p hp hq I) g=mean Q G := by
    rw [mean,iid_split p hp hq S]
    simp only [readG,←sum_mul]
    change (∑v,Q.mass v*((∑u,P.mass u)*G v))=_
    rw [P.total]
    simp [mean]
  rw [first,second,mean,iid_split p hp hq S]
  simp only [readF,readG,←mul_assoc,←sum_mul]
  change ∑v,(Q.mass v*mean P F)*G v=_
  calc _ = ∑v,mean P F*(Q.mass v*G v) := sum_congr rfl fun _ _=>by ring
       _ = _ := (mul_sum ..).symm

end
end BrownErdosSos
