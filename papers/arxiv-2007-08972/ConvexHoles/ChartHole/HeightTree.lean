import ConvexHoles.HortonSelection

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} {m : ℕ}

def treeCell (S : Finset α) (word : α → BinaryWord m) (p : Prefix) : Finset α :=
  S.filter fun x => p.Matches (word x)

@[simp] theorem mem_treeCell {S : Finset α} {word : α → BinaryWord m} {p : Prefix} {x : α} :
    x ∈ treeCell S word p ↔ x ∈ S ∧ p.Matches (word x) := mem_filter

theorem tree_child_disjoint (p : Prefix) (x : BinaryWord m) :
    ¬((p.child false).Matches x ∧ (p.child true).Matches x) := by
  rintro ⟨h,k⟩
  have e := h.2.symm.trans k.2
  change 2*p.addr.val+0=2*p.addr.val+1 at e
  omega

theorem tree_lo_lt_hi {p : Prefix} {x y : BinaryWord m}
    (lo : (p.child false).Matches x) (hi : (p.child true).Matches y) : x<y := by
  by_contra! h
  have q : y.val / 2^(m-(p.len+1)) ≤ x.val / 2^(m-(p.len+1)) :=
    Nat.div_le_div_right h
  have a := lo.2
  have b := hi.2
  change x.val/2^(m-(p.len+1))=2*p.addr.val+0 at a
  change y.val/2^(m-(p.len+1))=2*p.addr.val+1 at b
  omega

private theorem heavy_anchor_aux (S : Finset α) (w : α → BinaryWord m) (M : ℕ)
    (noFork : ∀ p : Prefix, (treeCell S w (p.child false)).card<M ∨
      (treeCell S w (p.child true)).card<M)
    (p : Prefix) (ne : (treeCell S w p).Nonempty) :
    ∃ x ∈ treeCell S w p, ∀ (q : Prefix) (b : Bool), p.len ≤ q.len →
      (q.child b).Matches (w x) → (treeCell S w (q.child (!b))).card < M := by
  by_cases deep : p.len < m
  · let b : Bool := decide ((treeCell S w (p.child false)).card ≤ (treeCell S w (p.child true)).card)
    have big : (treeCell S w (p.child (!b))).card ≤ (treeCell S w (p.child b)).card := by
      by_cases h : (treeCell S w (p.child false)).card ≤ (treeCell S w (p.child true)).card
      · simp [b,h]
      · simpa [b,h] using (le_of_not_ge h)
    have small : (treeCell S w (p.child (!b))).card < M := by
      rcases noFork p with hf|ht <;> cases k : b <;> simp_all <;> omega
    have hit : (treeCell S w (p.child b)).Nonempty := by
      obtain ⟨x,hx⟩ := ne
      obtain ⟨mem, hm⟩ := mem_treeCell.mp hx
      have child := Prefix.child_cases hm deep
      apply card_pos.mp
      rcases child with f|t
      · have pos : 0 < (treeCell S w (p.child false)).card :=
          card_pos.mpr ⟨x,mem_treeCell.mpr ⟨mem,f⟩⟩
        cases hb : b
        · exact pos
        · exact pos.trans_le (by simpa only [hb,Bool.not_true] using big)
      · have pos : 0 < (treeCell S w (p.child true)).card :=
          card_pos.mpr ⟨x,mem_treeCell.mpr ⟨mem,t⟩⟩
        cases hb : b
        · exact pos.trans_le (by simpa only [hb,Bool.not_false] using big)
        · exact pos
    obtain ⟨x,hx,rest⟩ := heavy_anchor_aux S w M noFork (p.child b) hit
    obtain ⟨inS,bc⟩ := mem_treeCell.mp hx
    have parent : p.Matches (w x) := by simpa using Prefix.matches_parent bc
    refine ⟨x,mem_treeCell.mpr ⟨inS,parent⟩,?_⟩
    intro q c len matchc
    by_cases eq : p.len=q.len
    · have qp : q=p := Prefix.matches_unique (by simpa using Prefix.matches_parent matchc) parent eq.symm
      subst q
      have cb : c=b := by
        cases c <;> cases hb : b <;> rw [hb] at bc <;> first | rfl | exact False.elim (tree_child_disjoint _ _ (by constructor <;> assumption))
      simpa [cb] using small
    · exact rest q c (by change p.len+1≤q.len; omega) matchc
  · obtain ⟨x,hx⟩ := ne
    refine ⟨x,hx,?_⟩
    intro q b len h
    have too := h.1
    change q.len+1≤m at too
    omega
termination_by m-p.len
decreasing_by change m-(p.len+1)<m-p.len; omega

theorem height_tree_anchor (S : Finset α) (w : α → BinaryWord m) (M : ℕ) (ne : S.Nonempty)
    (noFork : ∀ p : Prefix, (treeCell S w (p.child false)).card<M ∨
      (treeCell S w (p.child true)).card<M) :
    ∃ x ∈ S, ∀ (q : Prefix) (b : Bool), (q.child b).Matches (w x) →
      (treeCell S w (q.child (!b))).card < M := by
  obtain ⟨x,hx,h⟩ := heavy_anchor_aux S w M noFork Prefix.empty (by simpa [treeCell] using ne)
  exact ⟨x,(mem_treeCell.mp hx).1,fun q b => h q b (Nat.zero_le _)⟩

end
end ConvexHoles
