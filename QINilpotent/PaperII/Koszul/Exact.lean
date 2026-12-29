module

public import QINilpotent.PaperII.Koszul.Positivity

/-! Inversion on cycles suffices for exactness of the invariant Koszul complex. -/
@[expose] public section
namespace QINilpotent.PaperII.Koszul
open Module
open scoped RealInnerProductSpace

variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    {S : ∀ k, Submodule ℝ (Alt U W k)}

structure Slice (b : OrthonormalBasis I ℝ U) (X R : U →ₗ[ℝ] Module.End ℝ W)
    (S : ∀ k, Submodule ℝ (Alt U W k)) : Prop where
  commute : ∀ u v z, X u (X v z) = X v (X u z)
  adj : Adjoints X R
  descend : ∀ k, ∀ f ∈ S (k+1), down b X k f ∈ S k
  ascend : ∀ k, ∀ f ∈ S k, up R k f ∈ S (k+1)
  mixed : ∀ k, ∀ f ∈ S (k+1), ∃ μ > 0, Mixed X R μ f

def Trivial (R : U →ₗ[ℝ] Module.End ℝ W) (S : ∀ k, Submodule ℝ (Alt U W k)) : Prop :=
  ∀ f ∈ S 0, (∀ v u, R u (f v) = 0) → f = 0

theorem onto {Z : Submodule ℝ (Alt U W k)}
    (h : ∀ f ∈ Z, up R k f ∈ S (k+1))
    (d : ∀ f ∈ S (k+1), down b X k f ∈ Z)
    (p : ∀ f ∈ Z, down b X k (up R k f) = 0 → f = 0) :
    (S (k+1)).map (down b X k) = Z := by
  let L := ((down b X k).comp (up R k)).restrict (fun f a => d _ (h f a))
  have j : Function.Injective L := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun f hf =>
      Subtype.ext (p _ f.property (congrArg Subtype.val hf))))
  apply le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ => d _)
  intro f a
  obtain ⟨g,e⟩ := LinearMap.surjective_of_injective j ⟨f,a⟩
  exact ⟨_,h g g.property,congrArg Subtype.val e⟩

namespace Slice

theorem exact_at (a : Slice b X R S) (k : ℕ) :
    (S (k+2)).map (down b X (k+1)) = S (k+1) ⊓ LinearMap.ker (down b X k) := by
  apply onto (R := R)
  · exact fun f h => a.ascend _ _ h.1
  · exact fun f h => ⟨a.descend _ _ h,LinearMap.mem_ker.mpr (square a.commute f)⟩
  intro f hf
  obtain ⟨_,p,m⟩ := a.mixed k _ hf.1
  exact closed a.adj p m (LinearMap.mem_ker.mp hf.2)

theorem exact_zero (a : Slice b X R S) (t : Trivial R S) :
    (S 1).map (down b X 0) = S 0 := by
  refine onto (a.ascend 0) (a.descend 0) ?_
  intro f h z
  apply t _ h
  intro v
  apply highest a.adj (b := b)
  rw [← bottom,z,zero_apply]

end Slice

end QINilpotent.PaperII.Koszul
