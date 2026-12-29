module

public import QINilpotent.PaperII.Euler.Projection

/-! Taking fixed vectors is exact for compact groups. For the homology
calculation we represent a fixed class by a fixed cycle. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {C E F : Type*} [Group C] [TopologicalSpace C]
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    [Module.Finite ℝ E] [Module.Finite ℝ F]

omit [Module.Finite ℝ F] in
theorem rank_restriction (S : Submodule ℝ E) (d : E →ₗ[ℝ] F) :
    finrank ℝ (S.map d) + finrank ℝ (S ⊓ LinearMap.ker d : Submodule ℝ E) =
      finrank ℝ S := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  let _ : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℝ
  have hr := (d.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective S.subtype S.subtype_injective _).finrank_eq,
    Submodule.map_comap_subtype] at hr
  exact hr

namespace CompactAction

variable (ρ : CompactAction C E) (σ : CompactAction C F)

/-- Vectors whose images in the target are constant along orbits. -/
def constantOn (f : E →ₗ[ℝ] F) : Submodule ℝ E where
  carrier := {x | ∀ k, f (ρ.act k x) = f x}
  zero_mem' := fun k => by simp
  add_mem' := fun {_ _} a b k => by rw [map_add,map_add,map_add,a k,b k]
  smul_mem' := fun t _ a k => by rw [map_smul,map_smul,map_smul,a k]

/-- Equivariance of a differential. -/
def respects (d : E →ₗ[ℝ] F) : Prop :=
  ∀ k x, d (ρ.act k x) = σ.act k (d x)

include μ

theorem image (d : E →ₗ[ℝ] F) (h : ρ.respects σ d) :
    ρ.fixed.map d = LinearMap.range d ⊓ σ.fixed := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,fun k => (h k x).symm.trans (congrArg d (hx k))⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨ρ.average μ x,ρ.average_mem μ x,ρ.linear_constant μ d fun k => (h k x).trans (hx k)⟩

theorem fixed_representative {W : Type*} [AddCommMonoid W] [Module ℝ W]
    [Module.Finite ℝ W] (d : E →ₗ[ℝ] F) (h : ρ.respects σ d) (q : E →ₗ[ℝ] W) :
    (ρ.constantOn q ⊓ LinearMap.ker d : Submodule ℝ E).map q =
      (ρ.fixed ⊓ LinearMap.ker d : Submodule ℝ E).map q := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hz⟩,rfl⟩
    change d x = 0 at hz
    refine ⟨ρ.average μ x,⟨ρ.average_mem μ x,?_⟩,ρ.linear_constant μ q hx⟩
    exact (ρ.linear_constant μ d (x:=x) (by intro k; rw [h k,hz,map_zero])).trans hz
  · rintro ⟨x,⟨hx,hz⟩,rfl⟩
    exact ⟨x,⟨fun k => congrArg q (hx k),hz⟩,rfl⟩

end CompactAction

end QINilpotent.PaperII.Euler
