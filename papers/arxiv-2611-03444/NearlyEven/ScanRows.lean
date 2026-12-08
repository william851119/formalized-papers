import NearlyEven.ScanPrefix
import NearlyEven.ScanFibers
import EvenDegeneracy.Random.Stars

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V]
abbrev Tape (V : Type*) := Coord V→Bit

def edgeCoord (a b : V) : Coord V := if h : a=b then .inr a else .inl (pair a b h)

theorem edgeCoord_comm (a b : V) : edgeCoord a b=edgeCoord b a := by
  by_cases eq : a=b
  · subst b; rfl
  · simp only [edgeCoord,dif_neg eq,dif_neg (Ne.symm eq),Sum.inl.injEq]
    exact Subtype.ext Sym2.eq_swap

theorem edgeCoord_eq {a b c d : V} (ab : a≠b) :
    edgeCoord a b=edgeCoord c d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases cd : c=d
  · subst d; simp [edgeCoord,ab]; grind
  · simp only [edgeCoord,dif_neg ab,dif_neg cd,Sum.inl.injEq,Subtype.ext_iff,pair,Sym2.eq_iff]

def tapeEdge (u : Tape V) (a b : V) := if a=b then (0:Bit) else u (edgeCoord a b)
def tapeLabels (u : Tape V) (T : Finset V) (a : V) := u (.inr a)+∑b∈T,tapeEdge u a b

theorem tapeLabels_eq (u : Tape V) :
    tapeLabels u=labelAfter (decode (fun e=>u (.inl e))) (fun a=>u (.inr a)) := by
  funext T a
  simp only [tapeLabels,labelAfter]; congr 1
  apply sum_congr rfl; intro b _
  by_cases ab : a=b
  · simp [ab,tapeEdge]
  · have h := decode_edge (fun e=>u (.inl e)) (pair a b ab)
    change (decode (fun e=>u (.inl e))).Adj a b ↔ _ at h
    rcases bit_cases (u (.inl (pair a b ab))) with z|z <;> simp [tapeEdge,edgeBit,edgeCoord,ab,h,z]

def bundle (X Y : Finset V) := (X×ˢY).image (fun p=>edgeCoord p.1 p.2)

theorem mem_bundle {X Y : Finset V} {i : Coord V} :
    i∈bundle X Y ↔ ∃x∈X,∃y∈Y,edgeCoord x y=i := by
  simp [bundle]; grind

theorem bundle_card {X Y : Finset V} (dis : Disjoint X Y) : (bundle X Y).card=X.card*Y.card := by
  rw [bundle,card_image_of_injOn,card_product]
  intro a ha b hb eq
  obtain ⟨ax,ay⟩ := mem_product.mp ha
  obtain ⟨bx,by'⟩ := mem_product.mp hb
  have ab : a.1≠a.2 := fun e=>disjoint_left.mp dis ax (e ▸ ay)
  rcases (edgeCoord_eq ab).mp eq with same|rev
  · exact Prod.ext same.1 same.2
  · exact False.elim (disjoint_left.mp dis ax (rev.1 ▸ by'))

theorem edge_agree {X Y : Finset V} (_dis : Disjoint X Y) {u v : Tape V}
    (agree : AgreeOff (bundle X Y) u v) {a b : V}
    (off : ¬((a∈X ∧ b∈Y) ∨ (a∈Y ∧ b∈X))) : tapeEdge u a b=tapeEdge v a b := by
  by_cases e : a=b
  · simp [tapeEdge,e]
  · simp only [tapeEdge,if_neg e]
    apply agree
    rintro m
    obtain ⟨x,hx,y,hy,eq⟩ := mem_bundle.mp m
    rcases (edgeCoord_eq e).mp eq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto

theorem label_agree {X Y : Finset V} (dis : Disjoint X Y) {u v : Tape V}
    (agree : AgreeOff (bundle X Y) u v) (a : V) : u (.inr a)=v (.inr a) := by
  apply agree; intro m
  obtain ⟨x,hx,y,hy,eq⟩ := mem_bundle.mp m
  have ne : x≠y := fun e=>disjoint_left.mp dis hx (e ▸ hy)
  simp [edgeCoord,ne] at eq

theorem tape_congr {X Y : Finset V} (dis : Disjoint X Y) {u v : Tape V}
    (agree : AgreeOff (bundle X Y) u v) {a : V} {T : Finset V}
    (off : ∀b∈T,¬((a∈X ∧ b∈Y) ∨ (a∈Y ∧ b∈X))) : tapeLabels u T a=tapeLabels v T a := by
  rw [tapeLabels,tapeLabels,label_agree dis agree]
  exact congrArg _ (sum_congr rfl (fun b hb=>edge_agree dis agree (off b hb)))

theorem choice_congr {S T : Finset V} {a b : Labels V} (eq : ∀v∈S\T,a T v=b T v) :
    choice S a T=choice S b T := by
  unfold choice
  have e : ((S\T).filter (fun w=>a T w=0))=((S\T).filter (fun w=>b T w=0)) := by
    ext x; by_cases m : x∈S\T
    · simp [m,eq x m]
    · simp [m]
  dsimp only; simp only [e]

theorem prefix_off {S X Y : Finset V} {k : ℕ} {L : Fin k→Option V} (dis : Disjoint X Y)
    (ds : Disjoint X S) {u v : Tape V} (agree : AgreeOff (bundle X Y) u v)
    (h : Prefix S (tapeLabels u) L) : Prefix S (tapeLabels v) L := by
  have sub : past L k⊆S := (prefix_state h le_rfl) ▸ state_sub ..
  intro j
  rw [←h j]; apply choice_congr
  intro a ha
  apply tape_congr dis (fun i hi=>(agree i hi).symm)
  intro b hb
  have aoff : a∉X := fun hx=>disjoint_left.mp ds hx (mem_sdiff.mp ha).1
  have boff : b∉X := fun hx=>disjoint_left.mp ds hx (sub (past_mono L j.isLt.le hb))
  tauto

end
end NearlyEven.Scan
