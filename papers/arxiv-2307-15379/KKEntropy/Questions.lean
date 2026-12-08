import KKEntropy.SetApplication

namespace KKEntropy.Questions
open Finset

variable {V : Type*} [DecidableEq V]

/-- The three complements partition the six vertices. The third edge is uniquely
determined once the first two complementary pairs are specified. -/
def goodSix (H : Finset (Finset V)) (D : Finset V) : Bool :=
  decide (∃ A∈H, A⊆D ∧ ∃ B∈H, B⊆D ∧ Disjoint (D\A) (D\B) ∧ (D\A)∪(D\B)∈H)

theorem goodSix_iff (H : Finset (Finset V)) (D : Finset V) :
    goodSix H D = true ↔ ∃ A∈H, ∃ B∈H, ∃ C∈H, A⊆D ∧ B⊆D ∧ C⊆D ∧
      Disjoint (D\A) (D\B) ∧ Disjoint (D\A) (D\C) ∧ Disjoint (D\B) (D\C) ∧
      (D\A) ∪ (D\B) ∪ (D\C) = D := by
  simp only [goodSix,decide_eq_true_eq]
  constructor
  · rintro ⟨A,hA,subA,B,hB,subB,dab,mem⟩
    exact ⟨A,hA,B,hB,_,mem,subA,subB,by grind,dab,by rw [Finset.disjoint_left]; grind,by rw [Finset.disjoint_left]; grind,by ext; grind⟩
  · rintro ⟨A,hA,B,hB,C,hC,subA,subB,subC,dab,dac,dbc,cover⟩
    rw [Finset.disjoint_left] at dac dbc
    have eq : (D\A) ∪ (D\B)=C := by ext x; grind
    exact ⟨A,hA,subA,B,hB,subB,dab,eq ▸ hC⟩

def sixSets [Fintype V] (H : Finset (Finset V)) :=
  (univ.powersetCard 6).filter (fun D : Finset V => goodSix H D)

def Question5_1Bound (c : ℝ) : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))), (∀ A∈H,A.card=4) →
    ((sixSets H).card:ℝ)^2 ≤ c * (H.card:ℝ)^3

/-- The proposed optimal constant in Question 5.1. -/
def Question5_1Conjecture := Question5_1Bound (2/7)

/-- The two pure 4-sets and the mixed edges whose pair labels agree or are disjoint.
Vertices 0–3 are the x vertices and 4–7 are the corresponding y vertices. -/
def eightEdges : Finset (Finset (Fin 8)) :=
  {{0,1,2,3},{4,5,6,7},
   {0,1,4,5},{0,1,6,7},{0,2,4,6},{0,2,5,7},{0,3,4,7},{0,3,5,6},
   {1,2,5,6},{1,2,4,7},{1,3,5,7},{1,3,4,6},{2,3,6,7},{2,3,4,5}}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem question5_1_example : (∀ A∈eightEdges,A.card=4) ∧ eightEdges.card=14 ∧
    sixSets eightEdges=univ.powersetCard 6 := by decide +kernel

theorem question5_1_ratio : ((sixSets eightEdges).card:ℝ)^2/(eightEdges.card:ℝ)^3=2/7 := by
  rw [question5_1_example.2.2,card_powersetCard,card_univ,Fintype.card_fin,question5_1_example.2.1]
  norm_num [Nat.choose]

/-- In Question 5.2, the pair comprises the two peripheral vertices of a good 4-set. -/
def goodFour (E₂ E₃ : Finset (Finset V)) (D : Finset V) : Bool :=
  decide (∃ P∈E₂, P⊆D ∧ ∀ v∈P, D.erase v∈E₃)

def fourSets [Fintype V] (E₂ E₃ : Finset (Finset V)) :=
  (univ.powersetCard 4).filter (fun D : Finset V => goodFour E₂ E₃ D)

def Question5_2Bound (c : ℝ) : Prop :=
  ∀ (n : ℕ) (E₂ E₃ : Finset (Finset (Fin n))), (∀ A∈E₂,A.card=2) →
    (∀ A∈E₃,A.card=3) → ((fourSets E₂ E₃).card:ℝ)^2 ≤ c * E₂.card * (E₃.card:ℝ)^2

def Question5_2Conjecture := Question5_2Bound (3/2)

def colorSets [Fintype V] (δ : ℕ) (R B G : Finset (Finset V)) :=
  (univ.powersetCard (δ+3)).filter fun D => (∃ A∈R, A⊆D) ∧ (∃ A∈B,A⊆D) ∧ (∃ A∈G,A⊆D)

def Question5_3Bound (δ : ℕ) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (R B G : Finset (Finset (Fin n))),
    (∀ A∈R∪B∪G,A.card=δ+2) → Disjoint R B → Disjoint R G → Disjoint B G →
      ((colorSets δ R B G).card:ℝ)^2 ≤ c * R.card * B.card * G.card

def Question5_3Conjecture := ∀ δ, Question5_3Bound δ 2

end KKEntropy.Questions
