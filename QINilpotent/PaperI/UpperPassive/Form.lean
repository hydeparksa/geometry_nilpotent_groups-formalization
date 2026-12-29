module

public import QINilpotent.PaperI.UpperList.Free

/-! The alternating two-length implication restricted to the passive subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {F : Submodule ℝ U → Submodule ℝ U} {S : Submodule ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}

def orth (τ : U →ₗ[ℝ] Dual ℝ U) (S : Submodule ℝ U) : Submodule ℝ U :=
  S.dualAnnihilator.comap τ

theorem mem_orth {x : U} : x ∈ orth τ S ↔ ∀ y ∈ S, τ x y = 0 :=
  Submodule.mem_dualAnnihilator _

theorem perp_swap (skew : ∀ x y, τ x y = -τ y x) {B : Submodule ℝ U}
    (h : B ≤ orth τ S) : S ≤ orth τ B := by
  intro x hx
  exact mem_orth.mpr fun y hy => by rw [skew,(mem_orth.mp (h hy)) _ hx,neg_zero]

def Passive (F : Submodule ℝ U → Submodule ℝ U) (S : Submodule ℝ U)
    (τ : U →ₗ[ℝ] Dual ℝ U) : Prop :=
  ∀ ⦃A B⦄, A ≤ B → B ≤ S → F A ≤ orth τ (A ⊔ F B) → F A ≤ orth τ B ∧ A ≤ orth τ (F B)

theorem orth_mono {B : Submodule ℝ U} (h : S ≤ B) : orth τ B ≤ orth τ S :=
  fun _ hx => mem_orth.mpr fun y hy => mem_orth.mp hx y (h hy)

end QINilpotent.PaperI.Upper
