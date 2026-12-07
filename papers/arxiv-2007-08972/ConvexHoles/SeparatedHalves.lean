import ConvexHoles.GeometricLemmas
import Mathlib.Analysis.Convex.Hull

namespace ConvexHoles
open Set
open scoped Classical Pointwise Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

@[simp] theorem mem_shifted_iff {S : Finset E} {a x : E} :
    x∈shifted S a ↔ x-a∈S := by
  constructor
  · rintro hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    simpa using hs
  · intro hs
    exact Finset.mem_image.mpr ⟨x-a,hs,sub_add_cancel ..⟩

@[simp] theorem shifted_twice (S : Finset E) (a b : E) :
    shifted (shifted S a) b=shifted S (a+b) := by
  ext x
  simp only [mem_shifted_iff]
  rw [←sub_add_eq_sub_sub_swap]

@[simp] theorem shifted_zero (S : Finset E) : shifted S 0=S := by ext; simp

private theorem translate_eq_vadd (s : Set E) (a : E) : translate s a=a +ᵥ s := by
  change (fun x => x+a) '' s=(fun x => a+x) '' s
  simp only [add_comm a]

theorem hull_shift (s : Set E) (a : E) :
    convexHull ℝ (translate s a)=translate (convexHull ℝ s) a := by
  simp only [translate_eq_vadd,convexHull_vadd]

theorem interior_shift (s : Set E) (a : E) : interior (translate s a)=translate (interior s) a := by
  simp only [translate_eq_vadd,interior_vadd]

theorem above_shift (s : Set E) (a e : E) : above e (translate s a)=translate (above e s) a := by
  ext x
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,t,ht,rfl⟩
    exact ⟨q+t • e,⟨q,hq,t,ht,rfl⟩,by dsimp; ac_rfl⟩
  · rintro ⟨_,⟨q,hq,t,ht,rfl⟩,rfl⟩
    exact ⟨q+a,⟨q,hq,rfl⟩,t,ht,by dsimp; ac_rfl⟩

theorem mem_translate_iff {s : Set E} {a x : E} : x∈translate s a ↔ x-a∈s := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    simpa using hv
  · intro h
    exact ⟨x-a,h,sub_add_cancel ..⟩

theorem project_translate (e a : E) (s : Set E) :
    project e '' translate s a=translate (project e '' s) (project e a) := by
  simp only [translate,Set.image_image,map_add]

structure Separated (L R : Finset E) (e : E) : Prop where
  down : ∀ S⊆L∪R, ∀u∈L, (S∩R).Nonempty →
    project e u∈convInterior (project e '' (S : Set E)) →
    u∈interior (above (-e) (convexHull ℝ (S : Set E)))
  fill : ∀ S⊆L, ∀u∈L, u∈interior (above e (convexHull ℝ (S : Set E))) →
    ∀w∈R, u∈convInterior (insert w (S : Set E))

theorem separated_of_height (Q : Finset E) (e : E) {t : ℝ} (h : GoodHeight Q Q e t) :
    Separated Q (shifted Q (t • e)) e where
  down S hs u hu hit ins := lift_half_of_goodHeight Q Q S e h hs u hu hit ins
  fill S hs u hu above_ w hw := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have use := (h S hs {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v) u hu).1 above_
    simpa only [Finset.coe_singleton,translate,image_singleton,union_singleton] using use

theorem Separated.shift {L R : Finset E} {e : E} (ok : Separated L R e) (a : E) :
    Separated (shifted L a) (shifted R a) e := by
  have restore (S : Finset E) : (S : Set E)=translate (shifted S (-a) : Set E) a := by
    rw [←coe_shifted,shifted_twice,neg_add_cancel,shifted_zero]
  constructor
  · intro S sub u hu hit inside
    let A := shifted S (-a)
    have hs : A⊆L∪R := by
      intro x hx
      have h := sub (show x+a∈S by simpa [A] using hx)
      simpa only [Finset.mem_union,mem_shifted_iff,add_sub_cancel_right] using h
    have meet : (A∩R).Nonempty := by
      obtain ⟨x,hx⟩ := hit
      obtain ⟨xs,xr⟩ := Finset.mem_inter.mp hx
      exact ⟨x-a,Finset.mem_inter.mpr ⟨by simpa [A] using xs,mem_shifted_iff.mp xr⟩⟩
    rw [restore S,project_translate,convInterior,hull_shift,interior_shift,mem_translate_iff,←map_sub] at inside
    have ans := ok.down A hs (u-a) (mem_shifted_iff.mp hu) meet inside
    rwa [restore S,hull_shift,above_shift,interior_shift,mem_translate_iff]
  · intro S sub u hu ins w hw
    let A := shifted S (-a)
    have hs : A⊆L := by
      intro x hx
      have h := sub (show x+a∈S by simpa [A] using hx)
      simpa using h
    rw [restore S,hull_shift,above_shift,interior_shift,mem_translate_iff] at ins
    have ans := ok.fill A hs (u-a) (mem_shifted_iff.mp hu) ins (w-a) (mem_shifted_iff.mp hw)
    have eq : insert w (S : Set E)=translate (insert (w-a) (A : Set E)) a := by
      rw [restore S]
      simp [translate, A, Set.image_insert_eq]
    rwa [eq,convInterior,hull_shift,interior_shift,mem_translate_iff]

end
end ConvexHoles
