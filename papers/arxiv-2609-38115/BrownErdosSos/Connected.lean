import BrownErdosSos.CleanupPacking
import Mathlib.Data.Finset.Max

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- A nonempty family can be grown by repeatedly attaching an edge to an
earlier edge at a common t-set. -/
inductive TConnected (t : ℕ) : Graph V → Prop where
  | one (e : Finset V) : TConnected t {e}
  | attach {F : Graph V} {e p : Finset V} (old : TConnected t F)
      (parent : p∈F) (fresh : e∉F) (touch : t≤(e∩p).card) : TConnected t (insert e F)

variable {F H A : Graph V} {r d t k : ℕ}

theorem TConnected.nonempty (h : TConnected t F) : F.Nonempty := by
  cases h with
  | one => exact singleton_nonempty _
  | attach => exact insert_nonempty ..

/-- The growth-order definition has the usual cut property of connectedness. -/
theorem TConnected.closed (h : TConnected t F) (A : Graph V) (seed : ∃ e∈F,e∈A)
    (closed : ∀e∈F,e∈A → ∀p∈F,t≤(e∩p).card → p∈A) : F⊆A := by
  induction h with
  | one e => simpa using seed
  | @attach B e p hc hp fresh link ih =>
    obtain ⟨x,hx,xa⟩ := seed
    have oldSeed : ∃v∈B,v∈A := by
      rcases mem_insert.mp hx with rfl|xb
      · exact ⟨p,hp,closed _ (mem_insert_self ..) xa p (mem_insert_of_mem hp) link⟩
      · exact ⟨x,xb,xa⟩
    have sub := ih oldSeed (fun _ u q _ v=>closed _ (mem_insert_of_mem u) q _ (mem_insert_of_mem v))
    apply insert_subset ?_ sub
    exact closed p (mem_insert_of_mem hp) (sub hp) e (mem_insert_self ..) (by simpa [inter_comm] using link)

theorem TConnected.boundary (h : TConnected t F) (sub : A⊆F) (seed : A.Nonempty)
    (smaller : A.card<F.card) : ∃e∈A,∃p∈F,p∉A ∧ t≤(p∩e).card := by
  by_contra! fail
  obtain ⟨e,ae⟩ := seed
  have full := h.closed A ⟨e,sub ae,ae⟩ (by
    intro x _ ax p fp touch
    by_contra pa
    exact (fail x ax p fp pa).not_ge (by simpa [inter_comm] using touch))
  exact smaller.not_ge (card_le_card full)

/-- A connected piece containing a prescribed connected seed exists at
every intermediate size. In particular the seed can be a supporting diamond. -/
theorem TConnected.extend (h : TConnected t F) {a : ℕ} {A : Graph V} (sub : A⊆F)
    (old : TConnected t A) (lo : A.card≤a) (hi : a≤F.card) :
    ∃ B : Graph V,A⊆B ∧ B⊆F ∧ TConnected t B ∧ B.card=a := by
  by_cases eq : A.card=a
  · exact ⟨A,Subset.rfl,sub,old,eq⟩
  obtain ⟨e,ae,p,fp,pa,touch⟩ := h.boundary sub old.nonempty (by omega)
  obtain ⟨B,inside,bf,conn,size⟩ := TConnected.extend (A:=insert p A) h (insert_subset fp sub)
    (old.attach ae pa touch) (by rw [card_insert_of_notMem pa]; omega) hi
  exact ⟨B,(subset_insert ..).trans inside,bf,conn,size⟩
termination_by a-A.card
decreasing_by rw [card_insert_of_notMem pa]; omega

theorem TConnected.of_size (h : TConnected t F) {a : ℕ} (pos : 0<a) (hi : a≤F.card) :
    ∃ B⊆F,TConnected t B ∧ B.card=a := by
  obtain ⟨e,he⟩ := h.nonempty
  obtain ⟨B,_,bf,hb,bc⟩ := h.extend (singleton_subset_iff.mpr he) (.one e) (by rw [card_singleton]; omega) hi
  exact ⟨B,bf,hb,bc⟩

@[simp] theorem vertices_insert (e : Finset V) (B : Graph V) : vertices (insert e B)=e∪vertices B := by
  simp [vertices]

@[simp] theorem vertices_singleton (e : Finset V) : vertices ({e} : Graph V)=e := by simp [vertices]

theorem TConnected.vertex_bound (h : TConnected t F) (un : Uniform F (d+t)) :
    (vertices F).card ≤ d*F.card+t := by
  induction h with
  | one e => simpa using (un e (mem_singleton_self e)).le
  | @attach B e p hc parent fresh link ih =>
    have span := ih (un.mono (subset_insert ..))
    have touch := link.trans (card_le_card (inter_subset_inter_left (edge_subset_vertices parent)))
    have count := card_union_add_card_inter e (vertices B)
    rw [un e (mem_insert_self ..)] at count
    rw [vertices_insert,card_insert_of_notMem fresh,Nat.mul_succ]
    omega

theorem TConnected.realizes (h : TConnected t F) (un : Uniform F (d+t))
    {a : ℕ} (pos : 0<a) (hi : a≤F.card) : Realizes F d t a := by
  obtain ⟨B,sub,conn,bc⟩ := h.of_size pos hi
  exact ⟨pos,B,sub,bc,by simpa [bc] using conn.vertex_bound (un.mono sub)⟩

/-- In a clean free hypergraph every connected piece has fewer than k edges
and attains the exact tree vertex count. -/
theorem TConnected.tight (h : TConnected t F) (sub : F⊆H) (un : Uniform H (d+t))
    (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    F.card<k ∧ (vertices F).card=d*F.card+t := by
  have uf := un.mono sub
  have fewer : F.card<k := by
    by_contra! many
    obtain ⟨_,C,cf,cc,span⟩ := h.realizes uf hk many
    exact span.not_gt (free C (cf.trans sub) cc)
  have positive := card_pos.mpr h.nonempty
  have rem := remSize_spec hk positive
  refine ⟨fewer,le_antisymm (h.vertex_bound uf) ?_⟩
  by_contra! small
  exact clean F sub ⟨positive,fewer,small,h.realizes uf rem.1 rem.2.1⟩

end
end BrownErdosSos
