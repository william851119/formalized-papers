import ConvexHoles.SignatureRealization
import ConvexHoles.SignatureTransport
import ConvexHoles.SignaturePentagons

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Permutation parity extends the Boolean table of increasing triples to
all triples. Repeated vertices have zero oriented area, hence sign false. -/
def extendSigns {ι : Type*} [LinearOrder ι] (σ : ι→ι→ι→Bool) (a b c : ι) : Bool :=
  if a=b ∨ b=c ∨ a=c then false
  else if a<b then
    if b<c then σ a b c else if a<c then !σ a c b else σ c a b
  else if a<c then !σ b a c else if b<c then σ b c a else !σ c b a

private theorem sign_swap {a b c : Space 2} (nz : planarOrientation a b c≠0) :
    tripleSign a b c= !tripleSign a c b := by
  change decide (0<planarOrientation a b c) = !decide (0<planarOrientation a c b)
  rw [orientation_swap a b c]
  rcases lt_or_gt_of_ne nz with h|h <;> simp [h,h.not_gt]

theorem extendSigns_sound {n : ℕ} (V : Finset (Space 2)) (gp : GeneralPosition V)
    (p : Fin n ↪ ↥V) (a b c : Fin n) :
    extendSigns (fun i j k => tripleSign (p i).val (p j).val (p k).val) a b c =
      tripleSign (p a).val (p b).val (p c).val := by
  let s (i j k : Fin n) := tripleSign (p i).val (p j).val (p k).val
  have cyc (i j k : Fin n) : s i j k=s j k i := congrArg (fun x:ℝ => decide (0<x)) (orientation_cyclic ..)
  have different {i j : Fin n} (h : i≠j) : (p i).val≠(p j).val := fun e => h (p.injective (Subtype.ext e))
  have flip (i j k) (ij : i≠j) (ik : i≠k) (jk : j≠k) : s i j k = !s i k j :=
    sign_swap (orientation_nonzero gp (p i).property (p j).property (p k).property (different ij) (different ik) (different jk))
  change extendSigns s a b c=s a b c
  unfold extendSigns
  split
  · rename_i rep
    rcases rep with rfl|rfl|rfl <;> simp [s,tripleSign,planarOrientation,mul_comm]
  · rename_i ne
    obtain ⟨ab,bc,ac⟩ := not_or.mp ne |>.imp_right not_or.mp
    split
    · split
      · rfl
      · split
        · exact (flip a b c ab ac bc).symm
        · exact (cyc c a b)
    · split
      · rw [cyc b a c]
        exact (flip a b c ab ac bc).symm
      · split
        · exact (cyc a b c).symm
        · rw [cyc c b a,cyc b a c]
          exact (flip a b c ab ac bc).symm

private def imageLabels {V : Finset (Space 2)} (E : Space 2 ≃ₗ[ℝ] Space 2) :
    ↥V ≃ ↥(V.image E) :=
  Equiv.ofBijective (fun x : ↥V => ⟨E x.val,mem_image_of_mem _ x.property⟩) <| by
    refine ⟨fun x y eq => Subtype.ext (E.injective (congrArg Subtype.val eq)),?_⟩
    intro z
    obtain ⟨x,xv,eq⟩ := mem_image.mp z.property
    exact ⟨⟨x,xv⟩,Subtype.ext eq⟩

/-- A cycle certificate in normalized coordinates and arbitrary labels gives
a genuine hole in the original, untransformed set. -/
theorem labeled_five_hole {N : ℕ} (V : Finset (Space 2)) (gp : GeneralPosition V)
    (E : Space 2 ≃ₗ[ℝ] Space 2) (e : Fin N ≃ ↥V) (w : Fin 5 ↪ Fin N)
    (cert : FiveCycleCertificate (fun i j k => tripleSign (E (e i).val) (E (e j).val) (E (e k).val)) w) :
    univ.image (fun i => (e (w i)).val)∈holes V 5 := by
  let f := e.trans (imageLabels (V:=V) E)
  let v := w.trans f.toEmbedding
  have certV : FiveCycleCertificate (fun a b c : ↥(V.image E) => tripleSign a.val b.val c.val) v := by
    refine ⟨cert.1,?_⟩
    intro x out
    obtain ⟨j,rfl⟩ := f.surjective x
    exact cert.2 j (fun i eq => out i (congrArg f eq))
  have h := mem_holes.mp (certified_five_hole _ (generalPosition_linear_image E V gp) v certV)
  let A := univ.image (fun i => (e (w i)).val)
  have eq : univ.image (fun i => (v i).val)=A.image E := by
    rw [Finset.image_image]
    rfl
  rw [eq,card_image_of_injective _ E.injective] at h
  exact mem_holes.mpr ⟨h.1,(isHole_linear_image_iff E V A).mp h.2⟩

theorem labeled_divided_cycle {N : ℕ} (A B : Finset (Space 2)) (gp : GeneralPosition (A∪B))
    (E : Space 2 ≃ₗ[ℝ] Space 2) (e : Fin N ≃ ↥(A∪B)) (w : Fin 5 ↪ Fin N)
    (cert : FiveCycleCertificate (fun i j k => tripleSign (E (e i).val) (E (e j).val) (E (e k).val)) w)
    (left : ∃ i,(e (w i)).val∈A) (right : ∃ j,(e (w j)).val∈B) :
    (dividedHoles A B).Nonempty := by
  obtain ⟨i,ia⟩ := left
  obtain ⟨j,jb⟩ := right
  exact ⟨_,mem_filter.mpr ⟨labeled_five_hole _ gp E e w cert,
    ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ i),ia⟩⟩,
    ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ j),jb⟩⟩⟩⟩

end
end ConvexHoles
