import EvenDegeneracy.UWReplay

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ}

private def after (tr : List (Round V)) := (univ : Finset V) \ (removed tr).toFinset

private def pivotLive (tr : List (Round V)) (A : Finset V) (u : V) :=
  if u∈A then univ else if h : ∃r∈tr,r.pivot=u then h.choose.remaining else after tr

private def helperLive (tr : List (Round V)) (j : ℕ) :=
  if hj : j<(helpers tr).length then
    if h : ∃r,∃pre post,tr=pre++r::post ∧ r.move=.pair ((helpers tr).get ⟨j,hj⟩) ∧ r.used=j
    then h.choose.remaining else after tr
  else after tr

private def rowsRead (tr : List (Round V)) (B : Fin s→Finset V) (hs : 0<s)
    (extra : Bool) (A P : Finset V) : Finset (Finset (Pair V)) :=
  insert univ ((P.image (fun u=>star u (pivotLive tr A u))) ∪
    (range ((helpers tr).length+extra.toNat)).biUnion (fun j=>
      ((blockAt B hs j ∩ helperLive tr j).image (fun w=>star w (helperLive tr j)))))

private def masked {X : Type*} [DecidableEq X] (S : Finset X) (value : X→Bit) (x : X) :
    Option Bit := if x∈S then some (value x) else none

private theorem masked_eq {X : Type*} [DecidableEq X] (S : Finset X) (f g : X→Bit) :
    masked S f=masked S g ↔ ∀x∈S,f x=g x := by
  constructor
  · intro h x hx; simpa [masked,hx] using congrFun h x
  · intro h; funext x; by_cases hx : x∈S <;> simp [masked,hx,h]

private theorem helperLive_eq (F : Prefix V s) (j : ℕ) : helperLive F.tr j=F.liveRow j := by
  by_cases lt : j<F.order.length
  · obtain ⟨pre,post,split,mv,used⟩ := F.visited_spec ⟨j,lt⟩
    have ex : ∃r,∃pre post,F.tr=pre++r::post ∧ r.move=.pair (F.order.get ⟨j,lt⟩) ∧ r.used=j :=
      ⟨_,pre,post,split,mv,used⟩
    rw [helperLive,dif_pos (show j<(helpers F.tr).length from lt),Prefix.liveRow,dif_pos lt]
    split
    · rfl
    · rename_i no; exact (no ex).elim
  · simp [helperLive,Prefix.liveRow,show ¬j<(helpers F.tr).length from lt,lt,after,Prefix.left]

private theorem mem_rowsRead (F : Prefix V s) (extra : Bool) (A P : Finset V) (S : Finset (Pair V)) :
    S∈rowsRead F.tr F.B F.hs extra A P ↔ ∃i,F.fullRows extra A P i=S := by
  simp only [rowsRead,mem_insert,mem_union,mem_image,mem_biUnion,mem_range]
  constructor
  · rintro (rfl|⟨u,hu,rfl⟩|⟨j,hj,v,hv,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some (.inl ⟨u,hu⟩),rfl⟩
    · rw [helperLive_eq] at hv ⊢
      let k : (F.grid extra).Key := ⟨(⟨j,hj⟩,v),(F.candidate_index extra ⟨j,hj⟩ v).mp hv⟩
      exact ⟨some (.inr k),rfl⟩
  · rintro ⟨(_|(u|k)),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨u.val,u.property,rfl⟩)
    · refine Or.inr (Or.inr ⟨k.val.1.val,k.val.1.isLt,k.val.2,?_,?_⟩)
      · rw [helperLive_eq]; exact (F.candidate_index extra _ _).mpr k.property
      · rw [helperLive_eq]; rfl

/-- The transcript and every tagged parity and raw bit in the refined observation Γ.
The mask on the individual edges and the set of parity rows use the graph's own transcript. -/
def observation (G : SimpleGraph V) (B : Fin s→Finset V) (hs : 0<s) (targets : List V)
    (extra : Bool) (A P : Finset V) (σ : Finset (Pair V)) :=
  let tr := trace G B hs univ 0 targets
  let raw := potentialWithin A ∪ (univ \ (potentialWithin (after tr) ∪ σ))
  (tr,masked raw (encode G),masked (rowsRead tr B hs extra A P) (edgeParity G))

/-- Freezing the adaptive observation gives exactly the same event as requiring the
specified edge assignments and parity assignments on the fixed rows. -/
theorem observation_iff (F : Prefix V s) (extra : Bool) (A P : Finset V)
    (covers : ∀u∈F.targets,u∈P) (H : SimpleGraph V) :
    observation F.G F.B F.hs F.targets extra A P (F.grid extra).sigma =
      observation H F.B F.hs F.targets extra A P (F.grid extra).sigma ↔
    (∀e∈potentialWithin A ∪ (F.grid extra).sigma₁ F.left,encode F.G e=encode H e) ∧
      ∀i,edgeParity F.G (F.fullRows extra A P i)=edgeParity H (F.fullRows extra A P i) := by
  let trH := trace H F.B F.hs univ 0 F.targets
  let raw (tr : List (Round V)) := potentialWithin A ∪ (univ \ (potentialWithin (after tr) ∪ (F.grid extra).sigma))
  let rows (tr : List (Round V)) := rowsRead tr F.B F.hs extra A P
  change (F.tr,masked (raw F.tr) (encode F.G),masked (rows F.tr) (edgeParity F.G))=
    (trH,masked (raw trH) (encode H),masked (rows trH) (edgeParity H)) ↔ _
  constructor
  · intro h
    have eq := congrArg Prod.fst h
    change F.tr=trH at eq
    rw [←eq] at h
    obtain ⟨hr,hp⟩ := Prod.mk.inj (Prod.mk.inj h).2
    refine ⟨(masked_eq ..).mp hr,fun i=>(masked_eq ..).mp hp _ ((mem_rowsRead ..).mpr ⟨i,rfl⟩)⟩
  · rintro ⟨he,hq⟩
    have eq : trH=F.tr := F.replay extra A P covers H (fun e h=>he e (mem_union_right _ h)) hq
    rw [eq]
    congr 1
    apply Prod.ext
    · exact (masked_eq ..).mpr he
    · apply (masked_eq ..).mpr
      rintro S h
      obtain ⟨i,rfl⟩ := (mem_rowsRead ..).mp h
      exact hq i

end
end EvenDegeneracy.UW
