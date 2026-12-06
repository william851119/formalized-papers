import Rainbow.Entropy.Encode
import Rainbow.TriangleCount
import Rainbow.Sampling

namespace Rainbow.Entropy

open Counting
variable {V : Type u} {g : Graph V}

def firstTriangle (s : Sample g) : UnorderedTriangles g :=
  ⟨vertices s.1 s.2.x1 s.2.x2, ordered_isRainbow s.2.first⟩

def secondTriangle (s : Sample g) : UnorderedTriangles g :=
  ⟨vertices s.2.z s.2.z1 s.2.z2, ordered_isRainbow s.2.second⟩

def blueEdge (s : Sample g) : Set V := endpoints s.1 s.2.y

theorem first_root (s : Sample g) : Sampling.root (firstTriangle s) = s.1 := by
  let t : (x : V) × Rooted g x := ⟨s.1, ⟨(s.2.x1, s.2.x2), s.2.first⟩⟩
  have h : (rootedTriangleEquiv g) t = firstTriangle s := rfl
  unfold Sampling.root
  rw [← h, Equiv.symm_apply_apply]

/-- Once Δ is known, recording the unordered edge {vᵣ,u} carries the
same information as recording u. This also holds when u = v_g. -/
theorem triangle_edge_injective [Fintype V] :
    Function.Injective (fun p : UnorderedTriangles g × V =>
      (p.1, (endpoints (Sampling.root p.1) p.2 : Set V))) := by
  rintro ⟨d, u⟩ ⟨e, v⟩ h
  have hd := congrArg Prod.fst h
  change d = e at hd
  subst e
  have he := congrArg Prod.snd h
  change endpoints (Sampling.root d) u = endpoints (Sampling.root d) v at he
  have hu := congrFun he u
  have hv := congrFun he v
  unfold endpoints at hu hv
  have := Iff.of_eq hu
  have := Iff.of_eq hv
  congr 1
  grind

end Rainbow.Entropy
