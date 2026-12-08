import EntropyTuran.Tents.ExpandedForest
import EntropyTuran.Tents.Partition

namespace EntropyTuran.Tents.Expanded
open CliquePowers Extremal Finset Function
open scoped Classical
noncomputable section

/-- The maximal faces of the partial graph underlying F^(k,s)_(r+1).
Every outer vertex gives a core-plus-vertex face. The remaining maximal
faces are the pairs of outer vertices. -/
def facets (s r : ℕ) : Finset (Finset (Fin (r+1))) :=
  let C := initial s (r+1)
  (Cᶜ.image (fun v=>insert v C)) ∪ Cᶜ.powersetCard 2

def pattern (s r k : ℕ) := extension (facets s r) k

theorem facets_size {s r k : ℕ} (hs : 0<s) (sk : s<k) (kr : k≤r) :
    ∀E∈facets s r,E.card≤k := by
  intro E h
  rcases mem_union.mp h with left|right
  · obtain ⟨v,out,rfl⟩ := mem_image.mp left
    rw [card_insert_of_notMem (mem_compl.mp out),card_initial (by omega)]
    omega
  · have := (mem_powersetCard.mp right).2
    omega

private theorem pull_face {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {z : V→W} {G : Finset (Finset W)} {D : Finset V} (ok : allowed z G D)
    (e : U ↪ V) {S : Finset U} (inside : ∀u∈S,e u∈D) : allowed (z ∘ e) G S := by
  obtain ⟨inj,A,mem,sub⟩ := ok
  refine ⟨fun a ha b hb eq=>e.injective (inj (inside a ha) (inside b hb) eq),A,mem,?_⟩
  intro v h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact sub (mem_image_of_mem _ (inside _ hu))

private def index {r c N : ℕ} (S : Finset (Fin N)) (room : r+1-c≤S.card) :
    Fin (r+1) ↪ CutVertex c N := by
  let f : Fin (r+1-c) ↪ ↥S := (Fin.castLEEmb (room.trans_eq (Fintype.card_coe _).symm)).trans
    (Fintype.equivFin S).symm.toEmbedding
  let g (v : Fin (r+1)) : CutVertex c N :=
    if h : v.val<c then core ⟨v.val,h⟩ else wing (f ⟨v.val-c,by omega⟩).val
  refine ⟨g,?_⟩
  intro a b eq
  simp only [g] at eq
  split at eq <;> split at eq
  · exact Fin.ext (congrArg (fun j : Fin c=>j.val) (Sum.inl.inj eq))
  · contradiction
  · contradiction
  · have same := congrArg Fin.val (f.injective (Subtype.ext (Sum.inr.inj eq)))
    apply Fin.ext
    dsimp at same
    omega

private theorem index_core {r c N : ℕ} (S : Finset (Fin N)) (room : r+1-c≤S.card)
    (v : Fin (r+1)) (h : v.val<c) : index S room v=core ⟨v.val,h⟩ := by
  simp [index,h]

private theorem index_cases {r c N : ℕ} (S : Finset (Fin N)) (room : r+1-c≤S.card) (v : Fin (r+1)) :
    (∃a : Fin c,index S room v=core a) ∨ ∃m∈S,index S room v=wing m := by
  by_cases h : v.val<c
  · exact Or.inl ⟨_,index_core S room v h⟩
  · apply Or.inr
    unfold index
    simp only [Embedding.coeFn_mk,dif_neg h]
    exact ⟨_,Subtype.prop _,rfl⟩

variable {V : Type*} [DecidableEq V] {G : Finset (Finset V)} {s r k c d N : ℕ}

private theorem transfer {U : Type*} {a b : U} {A : Finset U} (eq : a=b) (h : b∈A) : a∈A :=
  eq.symm ▸ h

/-- If too many of the distinguished forests map to one assignment, its
images provide the core-plus-vertex faces and all pairs of the forbidden
extension. The smaller source core fits because s ≤ c. -/
theorem overlap (hs : 0<s) (sk : s<k) (kr : k≤r) (sc : s≤c) (dc : d≤c)
    (big : c+1≤k) (short : d+2≤k) (uni : Uniform G k) (free : ¬Hom (pattern s r k) G)
    (z : CutVertex c N→V) :
    (univ.filter (fun t : Fin N=>PartialHom (forest dc big short t).face G z)).card≤r-c := by
  let S := univ.filter (fun t : Fin N=>PartialHom (forest dc big short t).face G z)
  by_contra! excess
  have room : r+1-c≤S.card := by change r-c<S.card at excess; omega
  have spos : 0<S.card := by omega
  obtain ⟨t₀,seed⟩ := card_pos.mp spos
  let e : Fin (r+1) ↪ CutVertex c N := index S room
  have bagOK (t) (ht : t∈S) (u : CutVertex c N) : allowed z G (bag d t u) :=
    (mem_filter.mp ht).2 _ ((forest dc big short t).bag_face u)
  have rootFace (v : Fin (r+1)) :
      allowed (z ∘ e) G (insert v (initial s (r+1))) := by
    obtain ⟨m,hm,hv⟩ : ∃m∈S,e v∈bag d m (wing m) := by
      rcases index_cases S room v with ⟨a,ha⟩|⟨m,hm,hv⟩
      · exact ⟨t₀,seed,transfer ha ((cw t₀ a t₀).mpr (Or.inl rfl))⟩
      · exact ⟨m,hm,transfer hv ((ww m m m).mpr (Or.inl rfl))⟩
    apply pull_face (bagOK m hm (wing m)) e
    intro u hu
    rcases mem_insert.mp hu with rfl|coreMem
    · exact hv
    · have small := (mem_initial.mp coreMem).trans_le sc
      change index S room u∈_
      rw [index_core S room u small]
      exact (cw m _ m).mpr (Or.inl rfl)
  have together (a b : Fin (r+1)) : allowed (z ∘ e) G {a,b} := by
    have join (t : Fin N) (ht : t∈S) (u : CutVertex c N)
        (ha : e a∈bag d t u) (hb : e b∈bag d t u) : allowed (z ∘ e) G {a,b} :=
      pull_face (bagOK t ht u) e (by intro v h; rcases mem_insert.mp h with rfl|h; exact ha; simpa [mem_singleton.mp h] using hb)
    rcases index_cases S room a with ⟨A,eqA⟩|⟨A,hA,eqA⟩ <;>
      rcases index_cases S room b with ⟨B,eqB⟩|⟨B,hB,eqB⟩
    · exact join t₀ seed (wing t₀) (transfer eqA ((cw ..).mpr (Or.inl rfl))) (transfer eqB ((cw ..).mpr (Or.inl rfl)))
    · exact join B hB (wing B) (transfer eqA ((cw ..).mpr (Or.inl rfl))) (transfer eqB ((ww ..).mpr (Or.inl rfl)))
    · exact join A hA (wing A) (transfer eqA ((ww ..).mpr (Or.inl rfl))) (transfer eqB ((cw ..).mpr (Or.inl rfl)))
    · by_cases lt : A<B
      · exact join B hB (wing A) (transfer eqA ((ww ..).mpr (Or.inl rfl))) (transfer eqB ((ww ..).mpr (Or.inr ⟨rfl,lt⟩)))
      · rcases (le_of_not_gt lt).eq_or_lt with eq|lt'
        · subst B
          exact join A hA (wing A) (transfer eqA ((ww ..).mpr (Or.inl rfl))) (transfer eqB ((ww ..).mpr (Or.inl rfl)))
        · exact join A hA (wing B) (transfer eqA ((ww ..).mpr (Or.inr ⟨rfl,lt'⟩))) (transfer eqB ((ww ..).mpr (Or.inl rfl)))
  apply free
  have hom : PartialHom (generated (facets s r)) G (z ∘ e) := by
    rintro E ⟨F,hF,sub⟩
    apply allowed_mono sub
    rcases mem_union.mp hF with left|right
    · obtain ⟨v,_,rfl⟩ := mem_image.mp left
      exact rootFace v
    · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp right).2
      exact together a b
  obtain ⟨f,_,mapEdges⟩ := (proposition6_2 (facets_size hs sk kr) uni _).mp hom
  exact ⟨f,mapEdges⟩

end
end EntropyTuran.Tents.Expanded
