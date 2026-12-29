module

public import QINilpotent.PaperII.SerreQuotient.Raising

/-! Intertwining the two simple families suffices for equivariance of the quotient map. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    [DecidableEq ι] {A : Datum ι} {o : ι} {i j : Node o} {u v : Positive K A}
    {s : Chevalley K (A.base o) L} {τ : L →ₗ⁅K⁆ LieDerivation K M M}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Highest
variable (B : Highest A o s τ)
variable (h : Satisfies A B.images)

variable (π : upper K A o →ₗ⁅K⁆ M) (e : ∀ x, inl τ (π x) = lift K h x.val)
include e

theorem maps_extra : π ⟨_,top_letter K A o⟩ = B.x := by
  apply inl_injective τ
  rw [e]
  exact B.lift_extra h

theorem maps_up (i : Node o) (x : upper K A o) :
    τ (s.X i) (π x) = π (up K A i x) := by
  apply inl_injective τ
  rw [← right_left,e,e]
  change ⁅inr τ (s.X i),lift K h x.val⁆ = lift K h ⁅gen K A i.val,x.val⁆
  rw [LieHom.map_lie,B.lift_old]

theorem maps_down [Fintype ι] (i : Node o) (x : upper K A o) :
    τ (s.Y i) (π x) = π (down K A i x) := by
  apply inl_injective τ
  rw [← right_left,e,e]
  exact B.raising_upper h i x.property

theorem equivariant [Fintype ι] (g : s.generated = ⊤)
    {ρ : L →ₗ⁅K⁆ End K (upper K A o)} (m : s.Matches (system K A o) ρ)
    (z : L) (x : upper K A o) : τ z (π x) = π (ρ z x) := by
  let t := s.map (representation τ)
  have f : (z,representation τ z) ∈ s.graph t :=
    s.mem_graph g t ⟨fun _ => rfl,fun _ => rfl⟩ z
  apply s.graph_intertwine t ρ π.toLinearMap _ _ f x
  · intro j u
    rw [m.x]
    exact B.maps_up h π e j u
  · intro j u
    rw [m.y]
    exact B.maps_down h π e j u

end Highest

end QINilpotent.PaperII.Serre
