import VertexMinor.RectangularKernel

namespace VertexMinor.Bipartite
open EvenDegeneracy.Random Matrix Kernel
open scoped Classical
noncomputable section
variable {I J V : Type*}

/-- The biadjacency matrix on the original labels that have not been used for pivots. -/
structure Tracks (G : Ordered V) (row : I↪V) (col : J↪V) (A : Matrix I J Bit)
    (L : Set I) (R : Set J) : Prop where
  left : ∀ i∈L,row i∈G.left
  right : ∀ j∈R,col j∉G.left
  entry : ∀ i∈L,∀ j∈R, of_adj G.graph (row i) (col j) = A i j

theorem Tracks.live {G : Ordered V} {row : I↪V} {col : J↪V} {A L R}
    (B : Tracks G row col A L R) {u v} (hu : u∈L) (hv : v∈R) (e : A u v=1) :
    G.graph.Adj (row u) (col v) := by
  have h := (B.entry u hu v hv).trans e
  by_contra no
  simp [of_adj,no] at h

theorem Tracks.next {G : Ordered V} {row : I↪V} {col : J↪V} {A L R}
    (B : Tracks G row col A L R) {u v} (hu : u∈L) (hv : v∈R) (e : A u v=1) :
    Tracks (G.pivot _ _ (B.live hu hv e)) row col (schur A u v) (L\{u}) (R\{v}) := by
  have sep (i j) (hi : i∈L) (hj : j∈R) : row i≠col j :=
    fun eq=>B.right j hj (eq ▸ B.left i hi)
  constructor
  · rintro i ⟨hi,ni⟩
    exact (Ordered.exchanged_outside G (row.injective.ne ni) (sep i v hi hv)).mpr (B.left _ hi)
  · rintro j ⟨hj,nj⟩
    rw [show (G.pivot _ _ _).left=G.exchanged (row u) (col v) from rfl,
      Ordered.exchanged_outside G (sep u j hu hj).symm (col.injective.ne nj)]
    exact B.right _ hj
  · rintro i ⟨hi,ni⟩ j ⟨hj,nj⟩
    change of_adj (pivot G.graph (row u) (col v)) (row i) (col j)=_
    rw [pivot_outside (B.live hu hv e) (row.injective.ne ni) (sep i v hi hv) (sep u j hu hj).symm
      (col.injective.ne nj) (sep i j hi hj)]
    have no : ¬G.graph.Adj (row i) (row u) := fun h=>(G.cross h).mp (B.left i hi) (B.left u hu)
    rw [show of_adj G.graph (row i) (row u)=0 from if_neg no,zero_mul,add_zero,
      bit_symm G.graph (col j) (row u),B.entry i hi j hj,B.entry i hi v hv,B.entry u hu j hj]
    rfl

theorem Legal.realize {G : Ordered V} {row : I↪V} {col : J↪V} {A L R path}
    (h : Legal A path) (B : Tracks G row col A L R)
    (lp : ∀ e∈path,e.1∈L ∧ e.2∈R) :
    ∃ H, G.Pivots H ∧ Tracks H row col (after A path)
      (L\(path.map Prod.fst).toFinset) (R\(path.map Prod.snd).toFinset) := by
  classical
  induction h generalizing G L R with
  | nil => exact ⟨G,.refl,by simpa [after] using B⟩
  | @cons A u v path edge tail ih =>
    have uv := lp (u,v) (by simp)
    have step := B.next uv.1 uv.2 edge
    have nodup := (Legal.cons edge tail).disjoint
    simp only [List.map_cons,List.nodup_cons] at nodup
    have inside (e) (he : e∈path) : e.1∈L\{u} ∧ e.2∈R\{v} := by
      obtain ⟨a,b⟩ := lp e (.tail _ he)
      exact ⟨⟨a,fun eq=>nodup.1.1 (eq ▸ List.mem_map_of_mem he)⟩,
        ⟨b,fun eq=>nodup.2.1 (eq ▸ List.mem_map_of_mem he)⟩⟩
    obtain ⟨H,prior,rest⟩ := ih step inside
    exact ⟨H,(Ordered.Pivots.single G _ _ _).trans prior,by
      change Tracks H row col (after (schur A u v) path) _ _
      convert rest using 1 <;> ext x <;> simp [and_assoc]⟩

end
end VertexMinor.Bipartite
