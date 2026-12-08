import ColorfulKK.FourDirections
import ColorfulKK.RainbowFamilies
import ColorfulKK.PlaneTriangles

namespace ColorfulKK.FieldPlane
open Finset CliquePowers
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

abbrev rainbowFour := (graph K).rainbowCliques 4

private theorem ends_ne : ∀e : Fin 6,start e≠stop e := by decide
private theorem code_inj : Function.Injective (fun e : Fin 6=>({start e,stop e} : Finset (Fin 4))) := by decide
private theorem pair_code : ∀i j : Fin 4,i≠j→∃e,start e=i ∧ stop e=j ∨ start e=j ∧ stop e=i := by decide

private theorem represent (x : Fin 4→Pt K) {i j : Fin 4} (ne : i≠j) : ∃e,
    ({x i,x j} : Finset (Pt K))={x (start e),x (stop e)} ∧
    (graph K).color (x i) (x j)=(graph K).color (x (start e)) (x (stop e)) := by
  obtain ⟨e,⟨l,r⟩|⟨l,r⟩⟩ := pair_code i j ne
  · exact ⟨e,by rw [l,r],by rw [l,r]⟩
  · exact ⟨e,by rw [l,r,pair_comm],by rw [l,r]; exact (graph K).symm ..⟩

private theorem color_eq_det (x : Fin 4→Pt K) (inj : Function.Injective x) (e f : Fin 6) :
    (graph K).color (x (start e)) (x (stop e))=(graph K).color (x (start f)) (x (stop f)) ↔ det x e f=0 := by
  rw [color_of_ne K (inj.ne (ends_ne e)),color_of_ne K (inj.ne (ends_ne f)),Option.some.injEq,Equiv.apply_eq_iff_eq]
  exact slope_eq_iff_cross (inj.ne (ends_ne e)) (inj.ne (ends_ne f))

theorem four_set_iff (x : Fin 4→Pt K) (inj : Function.Injective x) :
    (graph K).AllColorsDistinct (univ.image x) ↔ Legal x := by
  have mem (i : Fin 4) : x i∈univ.image x := mem_image_of_mem x (mem_univ i)
  constructor
  · intro h e f ef eq
    have colors := (color_eq_det K x inj e f).mpr eq
    have sets := h.2 _ (mem (start e)) _ (mem (stop e)) _ (mem (start f)) _ (mem (stop f))
      (inj.ne (ends_ne e)) (inj.ne (ends_ne f)) colors
    have codes : ({start e,stop e} : Finset (Fin 4))={start f,stop f} := image_injective inj (by
      ext v
      simpa only [image_insert,image_singleton,mem_insert,mem_singleton] using (Finset.ext_iff.mp sets v))
    exact ef.ne (code_inj codes)
  · intro h
    refine ⟨fun a _ b _ ne=>by simp [color_of_ne K ne],?_⟩
    rintro _ ha _ hb _ hc _ hd ne neq color
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp hc
    obtain ⟨v,_,rfl⟩ := mem_image.mp hd
    obtain ⟨e,ee,ec⟩ := represent K x (fun ij=>ne (congrArg x ij))
    obtain ⟨f,ff,fc⟩ := represent K x (fun uv=>neq (congrArg x uv))
    have zero := (color_eq_det K x inj e f).mp (ec.symm.trans (color.trans fc))
    obtain rfl : e=f := by by_contra diff; exact legal_ne h diff zero
    ext p
    simpa only [mem_insert,mem_singleton] using Finset.ext_iff.mp (ee.trans ff.symm) p

private def liftFour (x : Fin 4→Pt K) (h : Legal x) : Ordered (rainbowFour K) 4 := by
  let a := Ordered.ofEmbedding (⟨x,legal_injective h⟩ : Fin 4 ↪ Pt K)
  have eq : a.1.val=univ.image x := (Ordered.vertices a).symm
  refine ⟨⟨a.1.val,(graph K).mem_rainbowCliques.mpr ⟨(mem_powersetCard.mp a.1.prop).2,?_⟩⟩,a.2⟩
  rw [eq]
  exact (four_set_iff K x (legal_injective h)).mpr h

def fourTuple : Ordered (rainbowFour K) 4 ≃ {x : Fin 4→Pt K // Legal x} where
  toFun a := ⟨Ordered.tuple a,(four_set_iff K _ (Ordered.tuple_injective a)).mp
    ((Ordered.vertices a).symm ▸ ((graph K).mem_rainbowCliques.mp a.1.prop).2)⟩
  invFun a := liftFour K a.val a.prop
  left_inv _ := Ordered.tuple_distinguishes rfl
  right_inv _ := rfl

theorem base_rainbow {x : Fin 4→Pt K} (h : Legal x) : (graph K).Rainbow (x 0) (x 1) (x 2) := by
  have inj := legal_injective h
  have c01 := color_of_ne K (inj.ne (by decide : (0:Fin 4)≠1))
  have c02 := color_of_ne K (inj.ne (by decide : (0:Fin 4)≠2))
  have c12 := color_of_ne K (inj.ne (by decide : (1:Fin 4)≠2))
  refine ⟨inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),by simp [c01],by simp [c02],by simp [c12],?_,?_,?_⟩
  · exact fun eq=>h 0 1 (by decide) ((color_eq_det K x inj 0 1).mp eq)
  · exact fun eq=>h 0 3 (by decide) ((color_eq_det K x inj 0 3).mp eq)
  · exact fun eq=>h 1 3 (by decide) ((color_eq_det K x inj 1 3).mp eq)

end
end ColorfulKK.FieldPlane
