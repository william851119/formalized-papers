import KKEntropy.Sample

namespace KKEntropy
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section

variable {X : Type*} {k : ℕ}

/-- Split off the last one or two coordinates of a tuple. -/
def peel (k : ℕ) (X : Type*) : (Fin (k+1)→X) ≃ ((Fin k→X)×X) :=
  (Fin.snocEquiv (fun _ : Fin (k+1) => X)).symm.trans (Equiv.prodComm _ _)

def peelTwo (k : ℕ) (X : Type*) : (Fin (k+2)→X) ≃ (((Fin k→X)×X)×X) :=
  (peel (k+1) X).trans ((peel k X).prodCongr (Equiv.refl X))

@[simp] theorem peel_symm (u : Fin k→X) (x : X) : (peel k X).symm (u,x) = Fin.snoc u x := rfl
@[simp] theorem peelTwo_symm (u : Fin k→X) (x y : X) :
    (peelTwo k X).symm ((u,x),y)=Fin.snoc (Fin.snoc u x) y := rfl

theorem push_equiv_mass {U W : Type*} [Fintype U] [Fintype W] (P : Law U) (e : U ≃ W) (w : W) :
    (push P e).mass w = P.mass (e.symm w) := by
  classical
  simp [push_mass,Equiv.apply_eq_iff_eq_symm_apply]

namespace Forbidding
variable {V : Type*} [DecidableEq V] {d : ℕ} {c : ℕ→ℕ}
variable (F : Forbidding V d c) (B : Finset (Finset V)) (ne : (F.family B).Nonempty)

def pairLaw {k : ℕ} (h : k+2≤d) : Law (((Fin k→Letters B)×Letters B)×Letters B) :=
  push (F.prefixLaw B ne h) (peelTwo k _)

def rowLaw {k : ℕ} (h : k+1≤d) : Law ((Fin k→Letters B)×Letters B) :=
  push (F.prefixLaw B ne h) (peel k _)

theorem pairLaw_fst {k} (h : k+2≤d) :
    push (F.pairLaw B ne h) Prod.fst = F.rowLaw B ne (by omega) := by
  simp only [pairLaw,rowLaw,prefixLaw,push_comp]
  rfl

theorem pairLaw_base {k} (h : k+2≤d) :
    push (F.pairLaw B ne h) (fun z => z.1.1) = F.prefixLaw B ne (by omega : k≤d) := by
  simp only [pairLaw,prefixLaw,push_comp]
  rfl

theorem pair_nats {k} (h : k+2≤d) : nats (F.pairLaw B ne h)=F.profile B ne (k+2) := by
  rw [F.profile_eq B ne h,pairLaw,nats_push_inj _ _ (peelTwo k _).injective]

theorem row_nats {k} (h : k+1≤d) : nats (F.rowLaw B ne h)=F.profile B ne (k+1) := by
  rw [F.profile_eq B ne h,rowLaw,nats_push_inj _ _ (peel k _).injective]

theorem pairLaw_mass {k} (h : k+2≤d) (u : Fin k→Letters B) (x y : Letters B) :
    (F.pairLaw B ne h).mass ((u,x),y) =
    (F.prefixLaw B ne h).mass (Fin.snoc (Fin.snoc u x) y) := push_equiv_mass ..

theorem rowLaw_mass {k} (h : k+1≤d) (u : Fin k→Letters B) (x : Letters B) :
    (F.rowLaw B ne h).mass (u,x) = (F.prefixLaw B ne h).mass (Fin.snoc u x) := push_equiv_mass ..

/-- Two consecutive letters have an exchangeable law even conditional on the entire prefix. -/
theorem pair_exchange (comp : ∀ S∈B,F.Compatible S)
    (disj : (B:Set (Finset V)).PairwiseDisjoint (fun S => F.tuples S d))
    {k} (h : k+2≤d) (u : Fin k→Letters B) (x y : Letters B) :
    (F.pairLaw B ne h).mass ((u,x),y) = (F.pairLaw B ne h).mass ((u,y),x) := by
  simp only [F.pairLaw_mass,F.prefixLaw_mass,word_snoc,F.card_family_prefix B comp disj]
  congr 2
  apply sum_congr rfl
  intro S _
  have same : Fin.snoc (Fin.snoc (word B u) x.val) y.val ∈ F.tuples S (k+2) ↔
      Fin.snoc (Fin.snoc (word B u) y.val) x.val ∈ F.tuples S (k+2) := by
    simp only [F.mem_tuples,bag_snoc,Fin.forall_fin_succ',Fin.snoc_castSucc,Fin.snoc_last]
    rw [Multiset.cons_swap y.val x.val]
    tauto
  simp [same]

/-- Bad alternatives encoded in the finite alphabet of the union. -/
def alternatives {k} (p : (Fin k→Letters B)×Letters B) : Finset (Letters B) :=
  univ.filter (fun y => y.val∈F.neighbors (bag (word B p.1)) p.2.val)

@[simp] theorem mem_alternatives {k} (u : Fin k→Letters B) (x y : Letters B) :
    y∈F.alternatives B (u,x) ↔ y.val∈F.neighbors (bag (word B u)) x.val := by simp [alternatives]

theorem alt_symm {k} (h : k+2≤d) (u : Fin k→Letters B) (x y : Letters B) :
    y∈F.alternatives B (u,x) ↔ x∈F.alternatives B (u,y) := by
  simp only [F.mem_alternatives]
  apply F.neighbors_symm
  simp; omega

theorem neighbor_row (comp : ∀ S∈B,F.Compatible S)
    (disj : (B:Set (Finset V)).PairwiseDisjoint (fun S => F.tuples S d))
    {k} (h : k+2≤d) (u : Fin k→Letters B) (x y : Letters B)
    (adj : y∈F.alternatives B (u,x)) :
    (F.rowLaw B ne (by omega)).mass (u,x) = (F.rowLaw B ne (by omega)).mass (u,y) := by
  simp only [F.rowLaw_mass,F.prefixLaw_mass,word_snoc,F.card_family_prefix B comp disj]
  congr 2
  apply sum_congr rfl
  intro S hs
  simp only [F.snoc_neighbor_mem (comp S hs) (by omega) ((F.mem_alternatives B u x y).mp adj)]

theorem alt_card (comp : ∀ S∈B,F.Compatible S) {k} (h : k+2≤d)
    (u : Fin k→Letters B) (x : Letters B) (pos : 0<(F.rowLaw B ne (by omega)).mass (u,x)) :
    (F.alternatives B (u,x)).card = c (k+1)-c k := by
  rw [F.rowLaw_mass,F.prefixLaw_pos] at pos
  obtain ⟨w,hw,ew⟩ := pos
  obtain ⟨S,hs,hw⟩ := mem_biUnion.mp hw
  have hm := F.prefix_mem (by omega : k+1≤d) hw
  rw [ew,word_snoc] at hm
  obtain ⟨hin,hgood⟩ := F.mem_tuples.mp hm
  rw [bag_snoc] at hgood
  have ha : (bag (word B u)).card+1<d := by simp; omega
  have contain (y : V) (adj : y∈F.neighbors (bag (word B u)) x.val) : y∈B.biUnion id := by
    apply mem_biUnion.mpr
    refine ⟨S,hs,F.neighbor_closed (comp S hs) ha ?_ adj (by simpa using hin (Fin.last k))⟩
    intro a ha
    obtain ⟨i,rfl⟩ := mem_bag.mp ha
    simpa using hin i.castSucc
  rw [←show (F.neighbors (bag (word B u)) x.val).card=c (k+1)-c k by
    simpa using F.neighbors_card ha hgood]
  apply card_bij (fun y _ => y.val) (fun y hy => (F.mem_alternatives ..).mp hy)
    (fun _ _ _ _ => Subtype.ext)
  exact fun y hy => ⟨⟨y,contain y hy⟩,(F.mem_alternatives ..).mpr hy,rfl⟩

theorem pair_avoids {k} (h : k+2≤d) (u : Fin k→Letters B) (x y : Letters B)
    (adj : y∈F.alternatives B (u,x)) : (F.pairLaw B ne h).mass ((u,x),y)=0 := by
  apply le_antisymm _ ((F.pairLaw B ne h).nonneg _)
  apply le_of_not_gt
  intro pos
  rw [F.pairLaw_mass,F.prefixLaw_pos] at pos
  obtain ⟨w,hw,ew⟩ := pos
  obtain ⟨S,_,hw⟩ := mem_biUnion.mp hw
  have hm := F.prefix_mem h hw
  simp only [ew,word_snoc,F.mem_tuples,bag_snoc] at hm
  exact ((F.neighbor_iff (A := bag (word B u)) (by simp; omega)).mp
    ((F.mem_alternatives ..).mp adj)).2.2 hm.2

end Forbidding
end
end KKEntropy
