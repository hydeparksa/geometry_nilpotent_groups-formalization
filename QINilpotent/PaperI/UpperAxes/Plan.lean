module

public import QINilpotent.PaperI.UpperForm.Hidden
public import QINilpotent.PaperI.LoopInfimum.Powers
public import Mathlib.Tactic.DeriveFintype

/-! The time, spatial and two auxiliary families. Auxiliary markings may coincide or vanish. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}

inductive Axis (ι κ Λ : Type) where
  | space : Option ι → Axis ι κ Λ
  | clock : Axis ι κ Λ
  | upper : κ → Axis ι κ Λ
  | lower : Λ → Axis ι κ Λ
  deriving Fintype, DecidableEq

structure Plan (A : Diagonal T ι) (τ : U →ₗ[ℝ] Dual ℝ U) (κ Λ : Type) where
  K : Submodule ℝ U
  hidden : K ≤ T.common
  iso : K ≤ orth τ K
  clean : ∀ i y, τ (A.e i) y = 0
  skew : ∀ x y, τ x y = -τ y x
  y : U
  time : y ∈ T.first
  silent : y ∈ orth τ T.common
  mixed : Bool
  hit : mixed = true → ∃ i, A.p i y ≠ 0
  heat : mixed = false → y ∈ T.common ∧ ∀ x, τ x y = -∑ i, A.p i x
  big : κ → U
  small : Λ → U
  big_span : Submodule.span ℝ (range big) = plus τ T.common K
  small_span : Submodule.span ℝ (range small) = T.common

namespace Plan
variable (P : Plan A τ κ Λ)

noncomputable def mark : Axis ι κ Λ → U
  | .space none => A.d
  | .space (some i) => A.e i
  | .clock => P.y
  | .upper j => P.big j
  | .lower j => P.small j

theorem upper_mem (j : κ) : P.big j ∈ plus τ T.common P.K :=
  P.big_span ▸ Submodule.subset_span (mem_range_self j)

theorem lower_mem (j : Λ) : P.small j ∈ T.common :=
  P.small_span ▸ Submodule.subset_span (mem_range_self j)

end Plan

end QINilpotent.PaperI.Upper
