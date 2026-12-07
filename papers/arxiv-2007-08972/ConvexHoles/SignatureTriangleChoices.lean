import ConvexHoles.SignatureClauseRules

namespace ConvexHoles
open SignatureLiteral
open scoped Classical
noncomputable section

private theorem directed_rotation {α : Type*} [LinearOrder α] (σ : α → α → α → Bool) (a b c : α) :
    extendSigns σ a b c = extendSigns σ b c a := by
  unfold extendSigns
  split_ifs <;> first | rfl | grind

private theorem triangle_rotate {α : Type*} [LinearOrder α] (σ : α → α → α → Bool) (p a b c : α)
    (h : InTriangleCertificate (extendSigns σ) p a b c) :
    InTriangleCertificate (extendSigns σ) p b c a :=
  ⟨(directed_rotation σ a b c).symm.trans h.1,h.2.2.1,h.2.2.2,h.2.1⟩

namespace SignatureObstruction
variable {l r : ℕ} (S : SignatureObstruction l r)

private theorem extreme_not_triangle {i j k m : ℕ} (ij : i<j) (jk : j<k) (km : k<m) (mn : m<l+r) :
    ¬InTriangleCertificate (extendSigns S.raw) i j k m ∧
    ¬InTriangleCertificate (extendSigns S.raw) i j m k ∧
    ¬InTriangleCertificate (extendSigns S.raw) m i j k ∧
    ¬InTriangleCertificate (extendSigns S.raw) m i k j := by
  have h := S.raw_packet ij jk km mn
  simp (disch := omega) only [InTriangleCertificate,extendSigns,if_neg,if_pos]
  generalize S.raw i j k = a, S.raw i j m = b, S.raw i k m = c, S.raw j k m = d at *
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [PacketAllowed]

def canonicalTriangles (l : ℕ) : List SignatureLiteral :=
  (List.range l).flatMap fun p => (List.range l).flatMap fun a =>
    (List.range l).flatMap fun b => (List.range l).filterMap fun c =>
      if a < min b c ∧ b ≠ c ∧ a < p ∧ p < max b c ∧ p ≠ b ∧ p ≠ c then
        some ⟨.triangle p a b c,true⟩ else none

theorem triangle_choices (mode : Bool) (witness : LeftTriangleWitness (l:=l) (r:=r) (extendSigns S.sign)) :
    ValidSignatureClause (S.atom mode) (canonicalTriangles l) := by
  obtain ⟨p,a,b,c,pl,al,bl,cl,inside⟩ := witness
  have distinct (i j k : Fin (l+r)) (h : extendSigns S.sign i j k = true) :
      i≠j ∧ j≠k ∧ i≠k := by
    by_contra! bad
    unfold extendSigns at h
    split at h <;> simp_all
  obtain ⟨ab,bc,ac⟩ := distinct a b c inside.1
  obtain ⟨_,bp,ap⟩ := distinct a b p inside.2.1
  obtain ⟨_,cp,_⟩ := distinct b c p inside.2.2.1
  suffices core : ∀ a b c : Fin (l+r), a.val<l → b.val<l → c.val<l → a<b → a<c →
      b≠c → p≠a → p≠b → p≠c → InTriangleCertificate (extendSigns S.sign) p a b c →
      ValidSignatureClause (S.atom mode) (canonicalTriangles l) by
    rcases lt_or_gt_of_ne ab with h|h
    · rcases lt_or_gt_of_ne ac with h'|h'
      · exact core a b c al bl cl h h' bc ap.symm bp.symm cp.symm inside
      · exact core c a b cl al bl h' (h'.trans h) ab cp.symm ap.symm bp.symm
          (triangle_rotate S.sign _ _ _ _ (triangle_rotate S.sign _ _ _ _ inside))
    · rcases lt_or_gt_of_ne bc with h'|h'
      · exact core b c a bl cl al h' h ac.symm bp.symm cp.symm ap.symm (triangle_rotate S.sign _ _ _ _ inside)
      · exact core c a b cl al bl (h'.trans h) h' ab cp.symm ap.symm bp.symm
          (triangle_rotate S.sign _ _ _ _ (triangle_rotate S.sign _ _ _ _ inside))
  intro a b c al bl cl ab ac bc pa pb pc ins
  have rawInside : InTriangleCertificate (extendSigns S.raw) p.val a.val b.val c.val := by
    simpa [InTriangleCertificate] using ins
  have pb' : p.val≠b.val := fun eq => pb (Fin.ext eq)
  have pc' : p.val≠c.val := fun eq => pc (Fin.ext eq)
  have ra : a.val<b.val := ab
  have rb : a.val<c.val := ac
  have lo : a.val<p.val := by
    by_contra! bad
    have p₀ : p.val<a.val := lt_of_le_of_ne bad (fun eq => pa (Fin.ext eq))
    rcases lt_or_gt_of_ne bc with b₀|c₀
    · exact (S.extreme_not_triangle p₀ ra b₀ c.isLt).1 rawInside
    · exact (S.extreme_not_triangle p₀ rb c₀ b.isLt).2.1 rawInside
  have hi : p.val<max b.val c.val := by
    by_contra! bad
    rcases lt_or_gt_of_ne bc with b₀|c₀
    · have cb : c.val<p.val := by omega
      exact (S.extreme_not_triangle ra b₀ cb p.isLt).2.2.1 rawInside
    · have bb : b.val<p.val := by omega
      exact (S.extreme_not_triangle rb c₀ bb p.isLt).2.2.2 rawInside
  refine ⟨⟨.triangle p.val a.val b.val c.val,true⟩,?_,rawInside⟩
  unfold canonicalTriangles
  refine List.mem_flatMap.mpr ⟨p.val,List.mem_range.mpr pl,List.mem_flatMap.mpr
    ⟨a.val,List.mem_range.mpr al,List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr bl,
      List.mem_filterMap.mpr ⟨c.val,List.mem_range.mpr cl,?_⟩⟩⟩⟩
  simp [ra,rb,lo,hi,pb',pc',show b.val≠c.val from fun eq => bc (Fin.ext eq)]

end SignatureObstruction
end
end ConvexHoles
