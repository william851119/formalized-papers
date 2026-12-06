import GLS.Basic

/-! In §2 an induced support is a t-clique S with one extra vertex u.
The missing edges are all incident with u. -/

namespace GLS
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
private theorem missing_singleton {S : Finset V} {u w : V}
    (h : ∀ x ∈ S.erase w, G.Adj u x) :
    (S.filter fun x ↦ ¬G.Adj u x) ⊆ {w} := by
  intro x hx
  obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
  by_contra he
  exact hn (h x (Finset.mem_erase.mpr ⟨by simpa using he,hx⟩))

omit [Fintype V] in
private theorem phi_in_clique {S : Finset V} {u w : V} (hu : u ∉ S) (hw : w ∈ S)
    (hc : G.IsClique S) (hs : 2 ≤ S.card) :
    w ∈ phiCenters G (insert u S) ↔ ∀ x ∈ S.erase w, G.Adj u x := by
  classical
  have hwu : w ≠ u := fun e ↦ hu (e ▸ hw)
  have he : (insert u S).erase w = insert u (S.erase w) := Finset.erase_insert_of_ne hwu.symm
  have hx : u ∉ S.erase w := fun h ↦ hu (Finset.mem_of_mem_erase h)
  have hc' : G.IsClique (S.erase w : Finset V) := hc.subset (Finset.erase_subset ..)
  have hn : (S.erase w).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw]; omega)
  obtain ⟨a,ha⟩ := hn
  have hadj := hc hw (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha).symm
  have cl : G.IsClique (insert u (↑(S.erase w) : Set V)) ↔ ∀ x ∈ S.erase w, G.Adj u x :=
    (G.isClique_insert_of_notMem (s := (↑(S.erase w) : Set V)) hx).trans (and_iff_right hc')
  simp only [phiCenters,Finset.mem_filter,Finset.mem_insert,hw,or_true,true_and,he,Finset.coe_insert,cl]
  exact ⟨And.left,fun h ↦ ⟨h,a,Or.inr ha,hadj⟩⟩

private theorem omega_in_clique {S : Finset V} {u w : V} (hu : u ∉ S) (hw : w ∈ S)
    (hc : G.IsClique S) :
    w ∈ omegaCenters G (insert u S) ↔ G.Adj u w := by
  classical
  have hwu : w ≠ u := fun e ↦ hu (e ▸ hw)
  have hx : u ∉ S.erase w := fun h ↦ hu (Finset.mem_of_mem_erase h)
  have he : (insert u S).erase w = insert u (S.erase w) := Finset.erase_insert_of_ne hwu.symm
  simp only [omegaCenters,Finset.mem_filter,Finset.mem_insert,hw,or_true,true_and,he]
  constructor
  · exact fun h ↦ (h.1 u (Or.inl rfl)).symm
  · intro h
    constructor
    · rintro x (rfl | hx')
      · exact h.symm
      · exact hc hw (Finset.mem_of_mem_erase hx') (Finset.ne_of_mem_erase hx').symm
    · refine ⟨u,Or.inl rfl,?_⟩
      rw [Finset.erase_insert hx]
      exact hc.subset (Finset.erase_subset ..)

private theorem omega_extra {S : Finset V} {u : V} (hu : u ∉ S) (hc : G.IsClique S)
    (hn : S.Nonempty) :
    u ∈ omegaCenters G (insert u S) ↔ ∀ x ∈ S, G.Adj u x := by
  classical
  simp only [omegaCenters, Finset.mem_filter,Finset.mem_insert_self,true_and,Finset.erase_insert hu]
  obtain ⟨a,ha⟩ := hn
  exact ⟨And.left,fun h ↦ ⟨h,a,ha,hc.subset (Finset.erase_subset ..)⟩⟩

omit [Fintype V] in
private theorem phi_extra {S : Finset V} {u : V} (hu : u ∉ S) (hc : G.IsClique S)
    (hn : ∃ x ∈ S, G.Adj u x) : u ∈ phiCenters G (insert u S) := by
  classical
  simpa only [phiCenters,Finset.mem_filter,Finset.mem_insert_self,true_and,Finset.erase_insert hu,hc] using hn

/-- Counts of admissible centers over a fixed clique plus one vertex.
Labelling the other vertices supplies the common t! factor. -/
theorem support_cases {S : Finset V} {u : V} (hu : u ∉ S) (hc : G.IsClique S)
    (ht : 3 ≤ S.card) (connected : ∃ x ∈ S, G.Adj u x) :
    let H := insert u S
    let k := (S.filter (G.Adj u)).card
    (k+2 ≤ S.card → (phiCenters G H).card = 1 ∧ (omegaCenters G H).card = k) ∧
    (k+1 = S.card → (phiCenters G H).card = 2 ∧ (omegaCenters G H).card = k) ∧
    (k = S.card → (phiCenters G H).card = S.card+1 ∧ (omegaCenters G H).card = S.card+1) := by
  classical
  let N := S.filter (G.Adj u)
  let D := S.filter fun x ↦ ¬G.Adj u x
  have partition : N.card+D.card=S.card := Finset.card_filter_add_card_filter_not ..
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  have he := phi_extra hu hc connected
  have phiSub : phiCenters G (insert u S) ⊆ insert u S := Finset.filter_subset ..
  have omegaSub : omegaCenters G (insert u S) ⊆ insert u S := Finset.filter_subset ..
  have hphi (w) (hw : w ∈ S) := phi_in_clique hu hw hc (by omega)
  have hom (w) (hw : w ∈ S) := omega_in_clique hu hw hc
  have ex := omega_extra hu hc hn
  have omegaMissing (h : 0 < D.card) : omegaCenters G (insert u S) = N := by
    obtain ⟨d,hd⟩ := Finset.card_pos.mp h
    have hn := (Finset.mem_filter.mp hd).2
    ext w
    by_cases hw : w=u
    · subst w
      simp [ex,N,hu,show ¬∀ x ∈ S, G.Adj u x from fun H ↦ hn (H _ (Finset.mem_filter.mp hd).1)]
    · by_cases hs : w∈S
      · simp [hom w hs,N,hs]
      · have no : w ∉ omegaCenters G (insert u S) := fun H ↦ hs ((Finset.mem_insert.mp (omegaSub H)).resolve_left hw)
        simp [no,N,hs]
  change (_ → _ ∧ _ = N.card) ∧ (_ → _ ∧ _ = N.card) ∧ _
  constructor
  · intro h
    change N.card+2 ≤ S.card at h
    have d : 2 ≤ D.card := by omega
    have set : phiCenters G (insert u S) = {u} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨he,fun w hw ↦ ?_⟩
      by_contra neq
      have hws := (Finset.mem_insert.mp (phiSub hw)).resolve_left neq
      have bd := Finset.card_le_card (missing_singleton ((hphi _ hws).mp hw))
      change D.card ≤ ({w}:Finset V).card at bd
      simp at bd
      omega
    simp [set,omegaMissing (by omega)]
  constructor
  · intro h
    change N.card+1=S.card at h
    have hd : D.card=1 := by omega
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hd
    have hzS : z∈S := (Finset.mem_filter.mp (show z∈D by simp [hz])).1
    have hzn : ¬G.Adj u z := (Finset.mem_filter.mp (show z∈D by simp [hz])).2
    have zu : z≠u := fun e ↦ hu (e ▸ hzS)
    have set : phiCenters G (insert u S) = {u,z} := by
      ext w
      by_cases hw : w=u
      · simp [hw,he]
      by_cases hws : w ∈ S
      · rw [hphi _ hws]
        simp only [Finset.mem_insert,Finset.mem_singleton,hw,false_or]
        constructor
        · intro H
          by_contra neq
          exact hzn (H _ (Finset.mem_erase.mpr ⟨Ne.symm neq,hzS⟩))
        · rintro rfl x hx
          by_contra bad
          have hxd : x∈D := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx,bad⟩
          exact Finset.ne_of_mem_erase hx (by simpa [hz] using hxd)
      · have no : w ∉ phiCenters G (insert u S) := fun H ↦ hws ((Finset.mem_insert.mp (phiSub H)).resolve_left hw)
        simp [no,hw,show w≠z from fun e ↦ hws (e ▸ hzS)]
    simp [set,zu.symm,omegaMissing (by omega)]
  · intro h
    change N.card=S.card at h
    have ha : ∀ x ∈ S, G.Adj u x := by
      intro x hx
      by_contra bad
      have pos := Finset.card_pos.mpr (show D.Nonempty from ⟨x,Finset.mem_filter.mpr ⟨hx,bad⟩⟩)
      omega
    have phiFull : phiCenters G (insert u S) = insert u S := by
      apply Finset.Subset.antisymm phiSub
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact he
      · exact (hphi w hw).mpr (fun x hx ↦ ha x (Finset.mem_of_mem_erase hx))
    have omFull : omegaCenters G (insert u S) = insert u S := by
      apply Finset.Subset.antisymm omegaSub
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ex.mpr ha
      · exact (hom w hw).mpr (ha w hw)
    simp [phiFull,omFull,hu]

theorem centers_le {t : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (ht : 3 ≤ t)
    (H : Finset V) (size : H.card=t+1) : (phiCenters G H).card ≤ (omegaCenters G H).card := by
  classical
  by_cases ne : (phiCenters G H).Nonempty
  · obtain ⟨u,hu⟩ := ne
    obtain ⟨hui,cl,conn⟩ := Finset.mem_filter.mp hu
    let S := H.erase u
    have hS : S.card=t := by simp [S,Finset.card_erase_of_mem hui,size]
    have he := support_cases (G:=G) (S:=S) (u:=u) (by simp [S]) cl (by omega) conn
    change _ ∧ _ ∧ _ at he
    have restore : insert u S = H := Finset.insert_erase hui
    rw [restore, hS] at he
    let k := (S.filter (G.Adj u)).card
    have kle : k ≤ t := hS ▸ Finset.card_le_card (Finset.filter_subset _ _)
    have kp : 0<k := by obtain ⟨v,hv,ha⟩ := conn; exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩⟩
    by_cases a : k+2 ≤ t
    · obtain ⟨h1,h2⟩ := he.1 a
      omega
    by_cases b : k+1=t
    · obtain ⟨h1,h2⟩ := he.2.1 b
      omega
    obtain ⟨h1,h2⟩ := he.2.2 (by change k=t; omega)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end GLS
