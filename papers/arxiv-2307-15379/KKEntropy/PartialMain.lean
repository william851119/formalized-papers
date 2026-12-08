import KKEntropy.SharpPartial
import KKEntropy.Joints.LineCount

namespace KKEntropy
open Finset CliquePowers Questions
open scoped Classical
noncomputable section

private theorem partial_finite {V : Type*} [DecidableEq V] [Fintype V] {r k : ℕ}
    (hk : k<r) (A H : Finset (Finset V)) (ua : ∀ D∈A,D.card=r) (uh : ∀ E∈H,E.card=r-1)
    (inc : PartialShadow A H (r-k)) (ne : A.Nonempty)
    (x : ℝ) (hx : ((r-k:ℕ):ℝ)≤x) (count : (A.card:ℝ)=realChoose x (r-k)) :
    realChoose x (r-k-1)≤(H.card:ℝ) := by
  apply theorem5_4_of_sharp_lines (k:=k) (by omega)
    (fun D h => (ua D h).trans (by omega))
    (fun E h => (uh E h).trans (by omega)) inc ne x hx count
  intro _ C
  simpa only [Fintype.card_coe] using Joints.sharp_lines C (by omega) hx (by simpa using count)

/-- The positive lower-index range of Theorem 5.4. Only finitely many vertices
occur in the two families, so no finiteness is required of the ambient type. -/
theorem theorem5_4_positive {V : Type*} [DecidableEq V] {r k : ℕ} (hk : k<r)
    (A H : Finset (Finset V)) (ua : ∀ D∈A,D.card=r) (uh : ∀ E∈H,E.card=r-1)
    (inc : PartialShadow A H (r-k)) (ne : A.Nonempty)
    (x : ℝ) (hx : ((r-k:ℕ):ℝ)≤x) (count : (A.card:ℝ)=realChoose x (r-k)) :
    realChoose x (r-k-1)≤(H.card:ℝ) := by
  classical
  let W := A.biUnion id∪H.biUnion id
  let cut (E : Finset V) := univ.filter (fun j : ↥W => j.val∈E)
  have project (E : Finset V) (sub : E⊆W) : (cut E).image Subtype.val=E := by
    ext v
    simp only [cut,mem_image,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨i,hi,eq⟩ => eq ▸ hi,fun hv => ⟨⟨v,sub hv⟩,hv,rfl⟩⟩
  have sa (D : Finset V) (h : D∈A) : D⊆W := fun x hx =>
    mem_union_left _ (mem_biUnion.mpr ⟨D,h,hx⟩)
  have sh (E : Finset V) (h : E∈H) : E⊆W := fun x hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨E,h,hx⟩)
  have inj {B : Finset (Finset V)} (sub : ∀E∈B,E⊆W) : Set.InjOn cut (B : Set (Finset V)) := by
    intro E hE D hD eq
    rw [←project E (sub E hE),←project D (sub D hD),eq]
  have size (E : Finset V) (sub : E⊆W) : (cut E).card=E.card := by
    rw [←card_image_of_injective (cut E) Subtype.val_injective,project E sub]
  have cardA := card_image_of_injOn (s:=A) (inj sa)
  have cardH := card_image_of_injOn (s:=H) (inj sh)
  rw [←cardH]
  apply partial_finite hk (A.image cut) (H.image cut)
  · intro X h
    obtain ⟨D,hD,rfl⟩ := mem_image.mp h
    exact (size D (sa D hD)).trans (ua D hD)
  · intro X h
    obtain ⟨E,hE,rfl⟩ := mem_image.mp h
    exact (size E (sh E hE)).trans (uh E hE)
  · intro X h
    obtain ⟨D,hD,rfl⟩ := mem_image.mp h
    apply (inc D hD).trans
    apply card_le_card_of_injOn cut
    · intro E he
      obtain ⟨hE,sub⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_image_of_mem _ hE,fun i hi => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hi).2⟩⟩
    · exact (inj sh).mono (filter_subset ..)
  · exact ne.image _
  · exact hx
  · rwa [cardA]

/-- Theorem 5.4, including the printed endpoint k=r. The binomial with
lower index −1 at that endpoint has its usual zero value. -/
theorem theorem5_4 {V : Type*} [DecidableEq V] {r k : ℕ} (_hr : 0<r) (hk : k≤r)
    (A H : Finset (Finset V)) (ua : ∀ D∈A,D.card=r) (uh : ∀ E∈H,E.card=r-1)
    (inc : PartialShadow A H (r-k)) (ne : A.Nonempty)
    (x : ℝ) (hx : ((r-k:ℕ):ℝ)≤x) (count : (A.card:ℝ)=realChoose x (r-k)) :
    (if k=r then 0 else realChoose x (r-k-1))≤(H.card:ℝ) := by
  rcases hk.eq_or_lt with eq | lt
  · simp [eq]
  · simpa only [if_neg lt.ne] using theorem5_4_positive lt A H ua uh inc ne x hx count

end
end KKEntropy
