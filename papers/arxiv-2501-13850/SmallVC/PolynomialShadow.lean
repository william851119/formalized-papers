import SmallVC.PolynomialFaces
import SmallVC.ShadowCompression
import Mathlib.Order.Interval.Finset.Fin

namespace SmallVC.Polynomial
open Finset FinsetFamily
open Finset.Colex
open scoped Classical
noncomputable section

private theorem shrink_segment {n r : ℕ} (S : Finset (Finset (Fin n)))
    (init : IsInitSeg S r) (m : ℕ) (hm : m≤S.card) :
    ∃ T : Finset (Finset (Fin n)), T.card=m ∧ IsInitSeg T r := by
  by_cases eq : m=S.card
  · exact ⟨S,eq.symm,init⟩
  · have non := card_pos.mp (by omega : 0<S.card)
    obtain ⟨top,ht,maximum⟩ := S.exists_max_image toColex non
    have next : IsInitSeg (S.erase top) r := by
      refine ⟨fun t h => init.1 (mem_erase.mp h).2,?_⟩
      intro x y hx hy
      refine mem_erase.mpr ⟨?_,init.2 (mem_erase.mp hx).2 hy⟩
      intro e
      rw [e] at hy
      exact hy.1.not_ge (maximum _ (mem_erase.mp hx).2)
    exact shrink_segment (S.erase top) next m (by rw [card_erase_of_mem ht]; omega)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem ht

private theorem segment_mono {n r : ℕ} {S T : Finset (Finset (Fin n))}
    (a : IsInitSeg S r) (b : IsInitSeg T r) (sizes : S.card ≤ T.card) : S⊆T := by
  rcases a.total b with sub|rev
  · exact sub
  · exact (eq_of_subset_of_card_le rev sizes).symm.subset

private theorem prefix_segment {n d : ℕ} (v : Fin n) : IsInitSeg ((Iio v).powersetCard d) d := by
  refine ⟨Set.sized_powersetCard _ _,?_⟩
  intro A B ha b
  refine mem_powersetCard.mpr ⟨fun x hx => mem_Iio.mpr ?_,b.2⟩
  exact Colex.forall_lt_mono b.1.le (fun y hy => mem_Iio.mp ((mem_powersetCard.mp ha).1 hy)) x hx

/-- Interpolate the shadow bound near the complete layer on k+1 vertices.
After colex compression, every missing d-face contains its last vertex.
A missing (d+1)-set can therefore contain at most d missing faces. -/
theorem shadow_slope {k d : ℕ} (big : d+1≤k) (E : Finset (Finset (Fin (k+2))))
    (uni : Uniform E (d+1)) (lo : k.choose (d+1)≤E.card)
    (hi : E.card≤(k+1).choose (d+1)) :
    ((k+1).choose d - (∂ E).card) * (k+1-d) ≤ d*((k+1).choose (d+1)-E.card) := by
  let v : Fin (k+2) := ⟨k,by omega⟩
  let w : Fin (k+2) := ⟨k+1,by omega⟩
  let A := Iio v
  let V := Iio w
  have av : A.card=k := Fin.card_Iio v
  have vv : V.card=k+1 := Fin.card_Iio w
  have shape : V=insert v A := by
    ext i
    change i∈Iio w ↔ i∈insert v (Iio v)
    simp only [mem_Iio,mem_insert]
    constructor
    · intro l
      change i.val<k+1 at l
      rcases Nat.lt_or_eq_of_le (show i.val≤k by omega) with lt|eq
      · exact Or.inr lt
      · exact Or.inl (Fin.ext eq)
    · rintro (rfl|lt)
      · change k<k+1; omega
      · change i.val<k at lt; change i.val<k+1; omega
  have base : IsInitSeg (V.powersetCard (d+1)) (d+1) := prefix_segment w
  obtain ⟨C,cardC,init⟩ := shrink_segment _ base E.card (by rwa [card_powersetCard,vv])
  have lift : A.powersetCard (d+1)⊆C := segment_mono (prefix_segment v) init (by
    rwa [card_powersetCard,av,cardC])
  have inside : C⊆V.powersetCard (d+1) := segment_mono init base (by rwa [cardC,card_powersetCard,vv])
  have kruskal : (∂ C).card≤(∂ E).card := colex_shadow_le uni cardC.le init
  let D := V.powersetCard d \ (∂ C)
  let G := V.powersetCard (d+1) \ C
  have gap (Z) (hz : Z∈D) : v∈Z := by
    obtain ⟨zv,absent⟩ := mem_sdiff.mp hz
    obtain ⟨sub,zc⟩ := mem_powersetCard.mp zv
    by_contra not
    have za : Z⊆A := by
      intro x hx
      have xin : x∈insert v A := shape ▸ sub hx
      exact (mem_insert.mp xin).resolve_left (fun eq => not (eq ▸ hx))
    have non : (A\Z).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset za,av,zc]; omega)
    obtain ⟨x,hx⟩ := non
    obtain ⟨xa,xz⟩ := mem_sdiff.mp hx
    apply absent
    exact mem_shadow_iff_insert_mem.mpr ⟨x,xz,lift (mem_powersetCard.mpr
      ⟨insert_subset xa za,by rw [card_insert_of_notMem xz,zc]⟩)⟩
  have each (Z) (hz : Z∈D) : k+1-d ≤ (G.bipartiteAbove (fun A B => A⊆B) Z).card := by
    obtain ⟨hZ,absent⟩ := mem_sdiff.mp hz
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hZ
    have n : (V\Z).card=k+1-d := by rw [card_sdiff_of_subset sub,vv,sz]
    rw [←n]
    apply card_le_card_of_injOn (fun x => insert x Z)
    · intro x hx
      obtain ⟨xv,xz⟩ := mem_sdiff.mp hx
      have missing : insert x Z∉C := fun m => absent (mem_shadow_iff_insert_mem.mpr ⟨x,xz,m⟩)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset xv sub,by rw [card_insert_of_notMem xz,sz]⟩,missing⟩,subset_insert ..⟩
    · intro x hx y _ eq
      change insert x Z=insert y Z at eq
      exact (mem_insert.mp (show x∈insert y Z from eq ▸ mem_insert_self x Z)).resolve_right (mem_sdiff.mp hx).2
  have cap (Y) (hy : Y∈G) : (D.bipartiteBelow (fun A B => A⊆B) Y).card ≤ d := by
    obtain ⟨yc,missing⟩ := mem_sdiff.mp hy
    obtain ⟨yv,sz⟩ := mem_powersetCard.mp yc
    have vm : v∈Y := by
      by_contra not
      apply missing (lift (mem_powersetCard.mpr ⟨?_,sz⟩))
      intro x hx
      have xin : x∈insert v A := shape ▸ yv hx
      exact (mem_insert.mp xin).resolve_left (fun eq => not (eq ▸ hx))
    let face := Y.erase v
    have mem : face∈Y.powersetCard d := mem_powersetCard.mpr ⟨erase_subset ..,by
      dsimp only [face]; rw [card_erase_of_mem vm,sz]; omega⟩
    have sub : D.bipartiteBelow (fun A B => A⊆B) Y ⊆ (Y.powersetCard d).erase face := by
      intro Z hz
      obtain ⟨zd,zy⟩ := mem_filter.mp hz
      refine mem_erase.mpr ⟨fun eq => ?_,mem_powersetCard.mpr ⟨zy,(mem_powersetCard.mp (mem_sdiff.mp zd).1).2⟩⟩
      have := gap _ zd
      simp [eq,face] at this
    have count := card_le_card sub
    rwa [card_erase_of_mem mem,card_powersetCard,sz,Nat.choose_succ_self_right,Nat.add_sub_cancel] at count
  have double := card_mul_le_card_mul (fun (A B : Finset (Fin (k+2))) => A⊆B) each cap
  have shsub : ∂ C ⊆ V.powersetCard d := by
    intro Z hz
    obtain ⟨Y,hy,zy,sz⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hz
    obtain ⟨yv,yc⟩ := mem_powersetCard.mp (inside hy)
    exact mem_powersetCard.mpr ⟨zy.trans yv,by omega⟩
  change (V.powersetCard d\∂ C).card*(k+1-d) ≤ (V.powersetCard (d+1)\C).card*d at double
  rw [card_sdiff_of_subset shsub,card_sdiff_of_subset inside,card_powersetCard,card_powersetCard,vv,cardC,
    Nat.mul_comm _ d] at double
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left kruskal _)).trans double

end
end SmallVC.Polynomial
