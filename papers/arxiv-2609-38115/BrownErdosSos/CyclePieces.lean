import BrownErdosSos.Crossings

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {B F : Graph V} {p q : Finset V} {d t : ℕ}

@[simp] theorem vertices_union (A B : Graph V) : vertices (A∪B)=vertices A∪vertices B := by
  ext v
  simp only [mem_vertices,mem_union]
  grind

/-- Joining edge-disjoint pieces across a common t-set preserves tightness. -/
theorem tight_union {A B : Graph V} {p : Finset V} (dis : Disjoint A B) (pc : p.card=t)
    (pa : p⊆vertices A) (pb : p⊆vertices B)
    (va : (vertices A).card≤d*A.card+t) (vb : (vertices B).card≤d*B.card+t) :
    (vertices (A∪B)).card≤d*(A∪B).card+t := by
  have lower := card_le_card (subset_inter pa pb)
  have count := card_union_add_card_inter (vertices A) (vertices B)
  rw [vertices_union,card_union_of_disjoint dis,Nat.mul_add]
  omega

/-- A mark of the auxiliary graph is carried by one edge or by its chosen
diamond. -/
structure Supported (t : ℕ) (F : Graph V) (p : Finset V) where
  edges : Graph V
  inside : edges⊆F
  connected : TConnected t edges
  contains : p⊆vertices edges
  small : edges.card≤2

theorem supported_shadow (h : p∈shadow F t) :
    ∃ S : Supported t F p,S.edges.card=1 := by
  obtain ⟨e,he,pe,_⟩ := mem_shadow.mp h
  exact ⟨⟨{e},singleton_subset_iff.mpr he,.one e,by simpa using pe,by simp⟩,card_singleton e⟩

def Crossings.supported (C : Crossings F t) (h : p∈C.sets) : Supported t F p :=
  ⟨_,C.inside p h,C.connected p h,C.contains p h,(C.size p h).le⟩

/-- Along the cycle, record the full prefix, a one-edge-shorter prefix
still carrying the outgoing mark, and the realization of every smaller size. -/
structure Prefix (d t : ℕ) (B : Graph V) (p : Finset V) : Prop where
  full : (vertices B).card≤d*B.card+t
  endpoint : p⊆vertices B
  shorter : ∃ A⊆B,A.card+1=B.card ∧ (vertices A).card≤d*A.card+t ∧ p⊆vertices A
  realizes : ∀a,0<a → a≤B.card → Realizes B d t a

theorem Prefix.start (conn : TConnected t F) (un : Uniform F (d+t))
    (S : Supported t F p) (room : S.edges.card<F.card) : Prefix d t F p := by
  obtain ⟨A,sa,af,ac,card⟩ := conn.extend S.inside S.connected
    (show S.edges.card≤F.card-1 by omega) (Nat.sub_le ..)
  refine ⟨conn.vertex_bound un,S.contains.trans (vertices_mono S.inside),
    ⟨A,af,by omega,ac.vertex_bound (un.mono af),S.contains.trans (vertices_mono sa)⟩,
    fun _ pos hi=>conn.realizes un pos hi⟩

/-- The endpoint correction in Claim 2.5: if a single added edge cannot
carry the incoming crossing mark, use two edges and shorten the first piece. -/
theorem Prefix.append (prev : Prefix d t B p) (conn : TConnected t F)
    (un : Uniform F (d+t)) (S : Supported t F p) (out : q⊆vertices F)
    (dis : Disjoint B F) (pc : p.card=t) : Prefix d t (B∪F) q := by
  obtain ⟨A,ab,ac,av,ap⟩ := prev.shorter
  have fv := conn.vertex_bound un
  have pf := S.contains.trans (vertices_mono S.inside)
  refine ⟨tight_union dis pc prev.endpoint pf prev.full fv,
    out.trans (vertices_mono subset_union_right),
    ⟨A∪F,union_subset_union ab Subset.rfl,?_,tight_union (dis.mono_left ab) pc ap pf av fv,
      out.trans (vertices_mono subset_union_right)⟩,?_⟩
  · rw [card_union_of_disjoint (dis.mono_left ab),card_union_of_disjoint dis]; omega
  intro a pos hi
  by_cases old : a≤B.card
  · obtain ⟨_,U,ub,ua,uv⟩ := prev.realizes a pos old
    exact ⟨pos,U,ub.trans subset_union_left,ua,uv⟩
  rw [card_union_of_disjoint dis] at hi
  by_cases fits : S.edges.card≤a-B.card
  · obtain ⟨U,su,uf,uc,ua⟩ := conn.extend S.inside S.connected fits (show a-B.card≤F.card by omega)
    have card : (B∪U).card=a := by rw [card_union_of_disjoint (dis.mono_right uf)]; omega
    exact ⟨pos,B∪U,union_subset_union Subset.rfl uf,card,card ▸
      tight_union (dis.mono_right uf) pc prev.endpoint (S.contains.trans (vertices_mono su))
        prev.full (uc.vertex_bound (un.mono uf))⟩
  · have small := S.small
    have disjoint := dis.mono ab S.inside
    have card : (A∪S.edges).card=a := by rw [card_union_of_disjoint disjoint]; omega
    exact ⟨pos,A∪S.edges,union_subset_union ab S.inside,card,card ▸
      tight_union disjoint pc ap S.contains av (S.connected.vertex_bound (un.mono S.inside))⟩

end
end BrownErdosSos
