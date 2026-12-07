import SmallVC.SingletonCountEncoding

namespace SmallVC.SingletonCount
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

def mixed (G : Finset α) (b : α→α) (d : ℕ) : Finset (Finset α) :=
  (G.powersetCard d).filter fun S => ∃ x∈S, ∃ y∈S, b x ≠ b y

theorem mem_mixed {G S : Finset α} {b : α→α} {d : ℕ} :
    S∈mixed G b d ↔ S∈G.powersetCard d ∧ ∃ x∈S, ∃ y∈S,b x≠b y := mem_filter

/-- Insert one of two vertices in distinct terminal classes into a (d−1)-set
avoiding the first vertex. Its image contains representatives of both classes. -/
theorem mixed_lower {G : Finset α} {b : α→α} {d : ℕ} (hd : 2≤d)
    {p q : α} (pG : p∈G) (qG : q∈G) (different : b p ≠ b q) :
    (G.card-1).choose (d-1) ≤ (mixed G b d).card := by
  let test (T : Finset α) : Prop := ∃ x∈T, b x ≠ b p
  let extend (T : Finset α) := if test T then insert p T else insert q T
  have count : ((G.erase p).powersetCard (d-1)).card = (G.card-1).choose (d-1) := by
    rw [card_powersetCard,card_erase_of_mem pG]
  have poutside {T} (h : T∈(G.erase p).powersetCard (d-1)) : p∉T :=
    fun hp => (mem_erase.mp ((mem_powersetCard.mp h).1 hp)).1 rfl
  have qoutside {T} (h : ¬test T) : q∉T := fun hq => h ⟨q,hq,different.symm⟩
  rw [←count]
  apply card_le_card_of_injOn extend
  · intro T ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    have into : T⊆G := sub.trans (erase_subset ..)
    by_cases h : test T
    · rw [show extend T=insert p T by simp [extend,h]]
      obtain ⟨x,xT,diff⟩ := h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset pG into,by
        rw [card_insert_of_notMem (poutside ht),sz]; omega⟩,
        x,mem_insert_of_mem xT,p,mem_insert_self ..,diff⟩
    · obtain ⟨x,xT⟩ := card_pos.mp (by omega : 0<T.card)
      have xp : b x=b p := by_contra fun ne => h ⟨x,xT,ne⟩
      rw [show extend T=insert q T by simp [extend,h]]
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset qG into,by
        rw [card_insert_of_notMem (qoutside h),sz]; omega⟩,
        x,mem_insert_of_mem xT,q,mem_insert_self ..,xp ▸ different⟩
  · intro T ht U hu eq
    change extend T=extend U at eq
    have pq : p ≠ q := fun e => different (congrArg b e)
    by_cases t : test T <;> by_cases u : test U
    · simpa [extend,t,u,erase_insert (poutside ht),erase_insert (poutside hu)] using congrArg (fun S => S.erase p) eq
    · have mem : p∈extend U := eq ▸ (by simp [extend,t] : p∈extend T)
      simp [extend,u,pq,poutside hu] at mem
    · have mem : p∈extend T := eq.symm ▸ (by simp [extend,u] : p∈extend U)
      simp [extend,t,pq,poutside ht] at mem
    · simpa [extend,t,u,erase_insert (qoutside t),erase_insert (qoutside u)] using congrArg (fun S => S.erase q) eq

/-- Two different bad terminals would require two vertices beyond the d good ones. -/
theorem mixed_omitted {F : Finset (Finset α)} {G : Finset α} {b : α→α} {z : α} {d : ℕ}
    (uni : Uniform F (d+1)) (bad : ∀ a∈G,b a∉G) (hz : z∉G)
    (closed : ∀ A∈F, ∀ a∈A, a∈G → b a∈A) {A : Finset α} (ha : A∈hitFamily F G) :
    encode G b z A ∉ mixed G b d := by
  intro m
  obtain ⟨base,x,hx,y,hy,diff⟩ := mem_filter.mp m
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp base
  have trace : encode G b z A = A∩G := by
    rw [← encode_inter bad hz (mem_filter.mp ha).2,inter_eq_left.mpr sub]
  have xg := sub hx
  have yg := sub hy
  have bx := closed A (mem_filter.mp ha).1 x (mem_inter.mp (trace ▸ hx)).1 xg
  have by' := closed A (mem_filter.mp ha).1 y (mem_inter.mp (trace ▸ hy)).1 yg
  have missx : b x∉encode G b z A := fun h => bad x xg (sub h)
  have missy : b y∉insert (b x) (encode G b z A) := by
    simp only [mem_insert]; exact fun h => h.elim diff.symm (fun hy' => bad y yg (sub hy'))
  have add : insert (b y) (insert (b x) (encode G b z A)) ⊆ A := by
    rw [trace]; exact insert_subset by' (insert_subset bx inter_subset_left)
  have bound := card_le_card add
  rw [card_insert_of_notMem missy,card_insert_of_notMem missx,sz,uni A (mem_filter.mp ha).1] at bound
  omega

/-- Claim 5.6(2). Two distinct terminal values exclude additional d-sets. -/
theorem claim5_6_two {n d : ℕ} {F : Finset (Finset (Fin n))} {G : Finset (Fin n)}
    {b : Fin n→Fin n} (hd : 2≤d) (uni : Uniform F (d+1))
    (bad : ∀ a∈G,b a∉G) (closed : ∀ A∈F, ∀ a∈A, a∈G → b a∈A)
    (distinct : ∃ p∈G, ∃ q∈G,b p≠b q) :
    (hitFamily F G).card + (n-1-G.card).choose d + (G.card-1).choose (d-1) ≤
      (n-1).choose d := by
  obtain ⟨p,pg,q,qg,diff⟩ := distinct
  have hz := bad p pg
  have sub : mixed G b d ⊆ target G (b p) d := by
    intro X h
    obtain ⟨m,x,hx,_⟩ := mem_mixed.mp h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
    exact target_mem.mpr ⟨sz,fun zX => hz (sub zX),x,mem_inter.mpr ⟨hx,sub hx⟩⟩
  have room := count_omissions uni bad hz closed _ sub
    (fun _ ha => mixed_omitted uni bad hz closed ha)
  rw [Fintype.card_fin] at room
  have count := mixed_lower hd pg qg diff
  omega

end
end SmallVC.SingletonCount
