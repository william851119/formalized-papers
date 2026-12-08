import ColorfulKK.ThreeResample
import ColorfulKK.EdgeCounts

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
namespace Graph
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def colorEdges (c : Fin r) :=
  (G.cliques 2).filter (fun S=>∃u∈S,∃v∈S,G.color u v=some c)

def directedColor (c : Fin r) := (G.colorEdges c).biUnion offDiag

theorem card_directedColor (c : Fin r) : (G.directedColor c).card≤2*(G.colorEdges c).card := by
  apply (card_biUnion_le (s:=G.colorEdges c) (t:=offDiag)).trans
  have sizes (S : Finset V) (h : S∈G.colorEdges c) : S.offDiag.card=2 := by
    rw [offDiag_card,(G.mem_cliques.mp (mem_filter.mp h).1).1]
  calc
    _ ≤ ∑_∈G.colorEdges c,2 := (sum_congr rfl sizes).le
    _ = _ := by simp [Nat.mul_comm]

theorem pair_mem_directedColor {d : ℕ} (a : G.Sample d) {i j : Fin d} (ij : i≠j)
    {c : Fin r} (hc : G.edgeColor i j a=some c) : G.pair i j a∈G.directedColor c := by
  refine mem_biUnion.mpr ⟨{G.vertex i a,G.vertex j a},mem_filter.mpr ⟨G.sample_pair_edge i j ij a,?_⟩,?_⟩
  · exact ⟨_,mem_insert_self ..,_,mem_insert_of_mem (mem_singleton_self _),hc⟩
  · exact mem_offDiag.mpr ⟨mem_insert_self ..,mem_insert_of_mem (mem_singleton_self _),G.vertices_ne a ij⟩

end Graph

namespace ThreeColors
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V 3)

def colorOfPair (p : V×V) : Fin 3 := (G.color p.1 p.2).getD 0
def chosenColor (a : Ω G) := colorOfPair G (G.pair 0 1 a)

private theorem some_get {x : Palette} (ok : x.isSome=true) : some (x.getD 0)=x := by
  cases x <;> simp_all

omit [DecidableEq V] in
theorem colorOfPair_spec (a : Ω G) {i j : Fin 3} (ij : i≠j) :
    some (colorOfPair G (G.pair i j a))=G.edgeColor i j a := some_get (G.colored a ij)

theorem color_mass (P : Law (Ω G)) (sym : G.Symmetric P) (c : Fin 3) :
    (push P (chosenColor G)).mass c=1/3 := by
  let col (i : Fin 3) (a : Ω G) := colorOfPair G (G.pair (next i) (prev i) a)
  have same (i : Fin 3) : push P (col i)=push P (chosenColor G) := by
    have h := congrArg (fun L=>push L (colorOfPair G)) (G.pair_symmetric sym (prev_ne_next i).symm (by decide : (0:Fin 3)≠1))
    change push P (colorOfPair G ∘ G.pair (next i) (prev i))=push P (colorOfPair G ∘ G.pair 0 1)
    simpa only [push_comp] using h
  have sumC (a : Ω G) : (∑i,if col i a=c then P.mass a else 0)=P.mass a := by
    have eq (i : Fin 3) : some (col i a)=base G a i := (colorOfPair_spec G a (prev_ne_next i).symm)
    have inj : Function.Injective (fun i=>col i a) := fun i j hij=>
      base_injective G a ((eq i).symm.trans ((congrArg some hij).trans (eq j)))
    let e := Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩
    calc
      _ = ∑i : Fin 3, if i=c then P.mass a else 0 := e.sum_comp (fun v=>if v=c then P.mass a else 0)
      _ = _ := by simp
  have sumAll : (∑i,(push P (col i)).mass c)=1 := by
    simp_rw [push_mass]
    rw [sum_comm]
    simpa only [sumC] using P.total
  simp only [same,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sumAll
  linarith

theorem color_edge_nonempty (a : Ω G) (c : Fin 3) : (G.colorEdges c).Nonempty := by
  obtain ⟨i,hi⟩ : ∃i,base G a i=some c := by
    rcases color_cases _ (base_present G a) (base_injective G a) (w:=some c) rfl with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  obtain ⟨S,hS,_⟩ := mem_biUnion.mp (G.pair_mem_directedColor a (prev_ne_next i).symm hi)
  exact ⟨S,hS⟩

theorem color_pair_bound (P : Law (Ω G)) (sym : G.Symmetric P) :
    3*nats (push P (G.pair 0 1))≤3*log 3+∑c : Fin 3,log (2*((G.colorEdges c).card:ℝ)) := by
  let C := chosenColor G
  let X := G.pair (k:=3) 0 1
  have cap := given_le_fiber P C X G.directedColor (fun a _=>
    G.pair_mem_directedColor a (by decide : (0:Fin 3)≠1) (colorOfPair_spec G a (by decide)).symm)
  have heights (a : Ω G) : log ((G.directedColor (C a)).card:ℝ)≤log (2*((G.colorEdges (C a)).card:ℝ)) := by
    apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨X a,G.pair_mem_directedColor a (by decide : (0:Fin 3)≠1)
      (colorOfPair_spec G a (by decide)).symm⟩))
    exact_mod_cast G.card_directedColor (C a)
  have avg := cap.trans (sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (heights a) (P.nonneg a)))
  rw [←push_expect P C (fun c=>log (2*((G.colorEdges c).card:ℝ)))] at avg
  have mass (c : Fin 3) : (push P C).mass c=1/3 := color_mass G P sym c
  simp only [mass,←mul_sum] at avg
  have entropy : nats (push P C)=log 3 := by simp only [nats,mass,term]; norm_num [log_div]; ring
  have jointEq : nats (push P (fun a=>(C a,X a)))=nats (push P X) := by
    rw [←nats_push_inj (push P X) (fun p=>(colorOfPair G p,p)) (fun _ _ e=>congrArg Prod.snd e),push_comp]
    rfl
  rw [given,jointEq,entropy] at avg
  linarith

end ThreeColors
end
end ColorfulKK
