import EntropyTuran.Tents.FourVertex

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real
noncomputable section

/-- The six-vertex triple system G₁ in Section 9.2. The triples through
vertex 5 use the five consecutive pairs in the cycle on 0,1,2,3,4. -/
def sixVertex : Finset (Finset (Fin 6)) :=
  {{5,0,1},{5,1,2},{5,2,3},{5,3,4},{5,4,0},
   {1,3,4},{0,2,4},{0,1,3},{1,2,4},{0,2,3}}

theorem sixVertex_uniform : Uniform sixVertex 3 := by unfold Uniform; decide
theorem sixVertex_card : sixVertex.card=10 := by decide
theorem sixVertex_pair : ∀ a b : Fin 6, a ≠ b →
    (sixVertex.filter (fun e => a∈e ∧ b∈e)).card=2 := by decide
theorem sixVertex_free : K4MinusFree sixVertex := by unfold K4MinusFree; decide

private def words : Finset (Fin 3 → Fin 6) := univ.filter (fun z => univ.image z ∈ sixVertex)
private theorem words_card : words.card=60 := by decide
private theorem words_nonempty : words.Nonempty := card_pos.mp (by rw [words_card]; decide)
private def raw : Law (Fin 3 → Fin 6) := uniform words words_nonempty

private def headVertex (z : Fin 3 → Fin 6) := z 0
private def tailPair (z : Fin 3 → Fin 6) := (z 1,z 2)
private theorem single_fiber : ∀ a : Fin 6, (words.filter (fun z => headVertex z=a)).card=10 := by decide
private theorem pair_fiber : ∀ a b : Fin 6, a ≠ b →
    (words.filter (fun z => tailPair z=(a,b))).card=2 := by decide

private theorem uniform_project {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (S : Finset U) (ne : S.Nonempty) (f : U → W) (b : W) :
    (push (uniform S ne) f).mass b = ((S.filter (fun z => f z=b)).card:ℝ)/S.card := by
  classical
  rw [push_mass]
  calc
    _ = ∑ z : U, if z∈S.filter (fun a => f a=b) then ((S.card:ℝ)⁻¹) else 0 := by
      apply sum_congr rfl
      intro z _
      by_cases hz : z∈S <;> by_cases same : f z=b <;> simp [uniform_mass,hz,same]
    _ = _ := by
      rw [←Finset.sum_filter]
      have h : univ.filter (fun x => x∈S.filter (fun a => f a=b)) = S.filter (fun a => f a=b) := by
        ext x
        simp
      rw [h]
      simp [div_eq_mul_inv]

private theorem projected_entropy {U W : Type*} [Fintype U] [Fintype W] (P : Law U)
    (f : U → W) {n : ℝ} (flat : ∀ a, 0<P.mass a → (push P f).mass (f a)=n⁻¹) :
    nats (push P f) = log n := by
  rw [nats_push]
  have eq (a) : P.mass a*log ((push P f).mass (f a)) = P.mass a*(-log n) := by
    rcases (P.nonneg a).eq_or_lt with zero | pos
    · simp [←zero]
    · rw [flat a pos,log_inv]
  simp only [eq,←sum_mul,P.total,one_mul,neg_neg]

private theorem word_valid (z : Fin 3 → Fin 6) (hz : z∈words) :
    Function.Injective z := by
  have h := sixVertex_uniform _ (mem_filter.mp hz).2
  have inj : Set.InjOn z (↑(univ : Finset (Fin 3))) := card_image_iff.mp (by simpa using h)
  exact fun _ _ eq => inj (mem_univ _) (mem_univ _) eq

private theorem word_law (ne : Nonempty (Ordered sixVertex 3)) : push (Ordered.law ne) Ordered.tuple = raw := by
  classical
  have total : Fintype.card (Ordered sixVertex 3)=60 := by rw [Ordered.card sixVertex_uniform,sixVertex_card]; decide
  apply Law.ext_mass
  intro z
  rw [push_mass]
  change _ = (uniform words words_nonempty).mass z
  rw [uniform_mass]
  by_cases ok : z∈words
  · let S := univ.image z
    have hS : S∈sixVertex := (mem_filter.mp ok).2
    let e : Fin 3 ≃ S := Equiv.ofBijective (fun j => (⟨z j,mem_image_of_mem _ (mem_univ _)⟩ : S)) (by
      refine ⟨fun a b eq => word_valid z ok (congrArg Subtype.val eq),?_⟩
      rintro ⟨v,hv⟩; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; exact ⟨j,rfl⟩)
    let a : Ordered sixVertex 3 := ⟨⟨S,hS⟩,e⟩
    have test (b : Ordered sixVertex 3) : b.tuple=z ↔ b=a :=
      ⟨fun eq => Ordered.tuple_distinguishes (eq : b.tuple=a.tuple),fun e => e ▸ rfl⟩
    simp [test,ok,words_card,Ordered.law_mass,total]
  · have no (a : Ordered sixVertex 3) : a.tuple≠z := by
      rintro rfl
      exact ok (mem_filter.mpr ⟨mem_univ _,by rw [Ordered.vertices]; exact a.1.prop⟩)
    simp [no,ok]

/-- The equality asserted in Section 9.2 for a uniformly sampled oriented edge.
There are 60 ordered edges, ten per first vertex and two per ordered pair
of distinct final vertices. -/
theorem sixVertex_ratio : ∃ P : Law (Ordered sixVertex 3),
    (∀ z, P.mass z=(60:ℝ)⁻¹) ∧ Spectral.Symmetric P ∧ ratio P 1=1/3 := by
  classical
  have ne := Ordered.inhabited (show sixVertex.Nonempty by decide) sixVertex_uniform
  let P := Ordered.law ne
  have total : Fintype.card (Ordered sixVertex 3)=60 := by rw [Ordered.card sixVertex_uniform,sixVertex_card]; decide
  have symm : Spectral.Symmetric P := Ordered.law_reindex ne
  refine ⟨P,fun z => (Ordered.law_mass ne z).trans (by rw [total]; norm_num),symm,?_⟩
  let first (z : Ordered sixVertex 3) := headVertex z.tuple
  let pair (z : Ordered sixVertex 3) := tailPair z.tuple
  have flat_first : nats (push raw headVertex) = log 6 := by
    apply projected_entropy
    intro z _
    rw [raw,uniform_project,single_fiber,words_card]; norm_num
  have flat_pair : nats (push raw tailPair) = log 30 := by
    apply projected_entropy
    intro z pos
    have hz : z∈words := by
      by_contra off
      simp [raw,uniform_mass,off] at pos
    have distinct : z 1 ≠ z 2 := (word_valid z hz).ne (by decide)
    rw [raw,uniform_project,show tailPair z=(z 1,z 2) from rfl,pair_fiber _ _ distinct,words_card]; norm_num
  have efirst : nats (push P first)=log 6 := by
    change nats (push P (headVertex ∘ Ordered.tuple))=_
    rw [←push_comp,show push P Ordered.tuple=raw from word_law ne,flat_first]
  have epair : nats (push P pair)=log 30 := by
    change nats (push P (tailPair ∘ Ordered.tuple))=_
    rw [←push_comp,show push P Ordered.tuple=raw from word_law ne,flat_pair]
  let D := Ioi (0 : Fin 3)
  have samePair (z z' : Ordered sixVertex 3) : onPositions D z=onPositions D z' ↔ pair z=pair z' := by
    constructor
    · intro h
      exact Prod.ext (congrFun h ⟨1,by decide⟩) (congrFun h ⟨2,by decide⟩)
    · intro h; funext ⟨i,hi⟩
      fin_cases i
      · simp [D] at hi
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
  have jointInj : Function.Injective (fun z : Ordered sixVertex 3 => (onPositions D z,first z)) := by
    intro z z' eq
    apply Ordered.tuple_distinguishes
    have pairs := (samePair z z').mp (congrArg Prod.fst eq)
    funext i
    fin_cases i
    · exact congrArg Prod.snd eq
    · exact congrArg Prod.fst pairs
    · exact congrArg Prod.snd pairs
  have full := nats_push_inj P _ jointInj
  have ps := (nats_fibers P (onPositions D) pair samePair).trans epair
  have efull : nats P=log 60 := (Ordered.nats_law ne).trans (by rw [total]; norm_num)
  change ratio P ((0 : Fin 3).val+1) = _
  rw [ratio_source P symm 0]
  change exp ((nats (push P (fun z => (onPositions D z,first z)))-nats (push P (onPositions D)))-
      nats (push P first))=_
  rw [full,ps,efull,efirst,exp_sub,exp_sub,exp_log (by norm_num),exp_log (by norm_num),exp_log (by norm_num)]
  norm_num

end
end EntropyTuran.Tents
