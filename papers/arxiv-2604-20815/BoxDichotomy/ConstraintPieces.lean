import BoxDichotomy.BicliqueCover
import BoxDichotomy.Canonical
import BoxDichotomy.Incidence
import BoxDichotomy.BoxHelly

namespace BoxDichotomy.Constraints
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} {V : P→Type*}

abbrev Domains (V : P→Type*) := (i:P)→Finset (V i)
def on (B : Family P V) (S : Domains V) : Family P (fun i=>S i) := fun i x=>B i x.val
def tuples [Fintype P] [∀i,Fintype (V i)] (B : Family P V) (S : Domains V) :=
  univ.filter (fun x : ∀i,V i=>(∀i,x i∈S i) ∧ Edge B x)
def sizes (S : Domains V) (i : P) := (S i).card
def incomplete (B : Family P V) (S : Domains V) (e : P×P) :=
  e.1≠e.2 ∧ ∃x∈S e.1,∃y∈S e.2,¬Meet (B e.1 x) (B e.2 y)
def constraints [Fintype P] (B : Family P V) (S : Domains V) := univ.filter (incomplete B S)

theorem mem_constraint [Fintype P] (B : Family P V) (S : Domains V) (e : P×P) :
    e∈constraints B S ↔ incomplete B S e := by simp [constraints]

theorem constraints_mono [Fintype P] (B : Family P V) {S T : Domains V} (sub : ∀i,T i⊆S i) :
    constraints B T ⊆ constraints B S := by
  intro e h
  obtain ⟨ne,x,hx,y,hy,miss⟩ := (mem_constraint ..).mp h
  exact (mem_constraint ..).mpr ⟨ne,x,sub _ hx,y,sub _ hy,miss⟩

theorem separated_on [Fintype P] {B : Family P V} (sep : Separated B) (S : Domains V) : Separated (on B S) :=
  ⟨fun i x=>sep.1 i x,fun i _ _ h=>Subtype.ext (sep.2 i h)⟩

theorem free_on {B : Family P V} {t : ℕ} (free : Free B t) (S : Domains V) : Free (on B S) t :=
  free_subfamily B _ (fun i=>Function.Embedding.subtype (·∈S i)) t free (fun _ h=>h)

def forget (S : Domains V) : ((i:P)→S i) ↪ ((i:P)→V i) :=
  ⟨fun x i=>(x i).val,fun _ _ eq=>funext (fun i=>Subtype.ext (congrFun eq i))⟩

theorem card_tuples [Fintype P] [∀i,Fintype (V i)] (B : Family P V) (S : Domains V) : (tuples B S).card=edgeCount (on B S) := by
  have eq : (univ.filter (Edge (on B S))).map (forget S)=tuples B S := by
    ext x
    simp only [mem_map,mem_filter,mem_univ,true_and,tuples]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨fun i=>(y i).property,hy⟩
    · rintro ⟨hs,hx⟩
      exact ⟨fun i=>⟨x i,hs i⟩,hx,rfl⟩
  rw [←eq,card_map,edgeCount]

theorem star_restricted [Fintype P] {B : Family P V} (sep : Separated B) (S : Domains V) (last : P)
    (star : ∀e∈constraints B S,e.1=last ∨ e.2=last) : Restricted (on B S) last := by
  refine ⟨separated_on sep S,?_⟩
  intro v
  cases isEmpty_or_nonempty {i : P // i≠last} with
  | inl h => exact ⟨fun _=>0,fun i=>isEmptyElim i⟩
  | inr h =>
    apply observation4_2 (fun i=>(on B S) i.val (v i))
    intro i j diff
    by_contra bad
    have edge : (i.val,j.val)∈constraints B S := (mem_constraint ..).mpr
      ⟨fun eq=>diff (Subtype.ext eq),(v i).val,(v i).property,(v j).val,(v j).property,bad⟩
    exact (star _ edge).elim i.property j.property

def narrow (S : Domains V) {a b : P} (T : Cover.Tile (S a) (S b)) : Domains V :=
  Function.update (Function.update S a (T.1.map (Function.Embedding.subtype _))) b
    (T.2.map (Function.Embedding.subtype _))

theorem narrow_left (S : Domains V) {a b : P} (ne : a≠b) (T : Cover.Tile (S a) (S b)) :
    narrow S T a=T.1.map (Function.Embedding.subtype _) := by simp [narrow,ne]
theorem narrow_right (S : Domains V) {a b : P} (T : Cover.Tile (S a) (S b)) :
    narrow S T b=T.2.map (Function.Embedding.subtype _) := by simp [narrow]
theorem narrow_sub (S : Domains V) {a b : P} (ne : a≠b) (T : Cover.Tile (S a) (S b)) :
    ∀i,narrow S T i⊆S i := by
  intro i x hx
  by_cases eq : i=a
  · subst i
    rw [narrow_left S ne] at hx
    obtain ⟨w,_,rfl⟩ := mem_map.mp hx
    exact w.property
  by_cases eq' : i=b
  · subst i
    rw [narrow_right] at hx
    obtain ⟨w,_,rfl⟩ := mem_map.mp hx
    exact w.property
  simpa [narrow,eq,eq'] using hx

theorem narrow_size (S : Domains V) {a b : P} (ne : a≠b) (T : Cover.Tile (S a) (S b)) :
    sizes (narrow S T) a=T.1.card ∧ sizes (narrow S T) b=T.2.card := by
  simp [sizes,narrow_left S ne,narrow_right]

theorem narrow_complete [Fintype P] {B : Family P V} (S : Domains V) {a b : P} (ne : a≠b)
    (T : Cover.Tile (S a) (S b)) (whole : Cover.complete (fun x y=>Meet (B a x.val) (B b y.val)) T) :
    (a,b)∉constraints B (narrow S T) := by
  intro h
  obtain ⟨_,x,hx,y,hy,noMeet⟩ := (mem_constraint ..).mp h
  change x∈narrow S T a at hx
  change y∈narrow S T b at hy
  rw [narrow_left S ne] at hx
  rw [narrow_right] at hy
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  exact noMeet (whole u hu v hv)

theorem narrow_covers [Fintype P] [∀i,Fintype (V i)] {B : Family P V} (S : Domains V) {a b : P} (ne : a≠b)
    {p q : ℕ} (C : Cover.Certificate (fun x y=>Meet (B a x.val) (B b y.val)) p q) :
    tuples B S ⊆ C.tiles.biUnion (fun T=>tuples B (narrow S T)) := by
  intro x hx
  obtain ⟨dom,w,hit⟩ := (mem_filter.mp hx).2
  obtain ⟨T,hT,hu,hv⟩ := C.covers ⟨x a,dom a⟩ ⟨x b,dom b⟩ ⟨w,hit a,hit b⟩
  apply mem_biUnion.mpr
  refine ⟨T,hT,mem_filter.mpr ⟨mem_univ _,?_,w,hit⟩⟩
  intro i
  by_cases eq : i=a
  · subst i; rw [narrow_left S ne]; exact mem_map.mpr ⟨_,hu,rfl⟩
  by_cases eq' : i=b
  · subst i; rw [narrow_right]; exact mem_map.mpr ⟨_,hv,rfl⟩
  simpa [narrow,eq,eq'] using dom i

/-- Follow a tile with at least the average number of full hyperedges. -/
theorem heavy_tile [Fintype P] [∀i,Fintype (V i)] {B : Family P V} (S : Domains V) {a b : P} (ne : a≠b)
    {p q K : ℕ} (C : Cover.Certificate (fun x y=>Meet (B a x.val) (B b y.val)) p q)
    (limit : C.tiles.card≤K) (pos : 0<(tuples B S).card) :
    ∃T∈C.tiles,(tuples B S).card≤K*(tuples B (narrow S T)).card := by
  let cnt (T : Cover.Tile (S a) (S b)) := (tuples B (narrow S T)).card
  have ub := (card_le_card (narrow_covers S ne C)).trans (card_biUnion_le ..)
  have nonempty : C.tiles.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨T,hT,_⟩ := mem_biUnion.mp (narrow_covers S ne C hx)
    exact ⟨T,hT⟩
  obtain ⟨T,mem,largest⟩ := exists_max_image C.tiles cnt nonempty
  refine ⟨T,mem,ub.trans ?_⟩
  exact (sum_le_card_nsmul _ _ (cnt T) largest).trans (Nat.mul_le_mul_right _ limit)

end
end BoxDichotomy.Constraints
