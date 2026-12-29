module

public import QINilpotent.PaperI.AreaRows.Actual

/-! Paper I §11. The mixed rows and the three spaces of one-sided readings. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U : Type*} [AddCommGroup U] [Module ℝ U] (T : Triple U ℝ) (B : Submodule ℝ U)

def mixed : Submodule ℝ (Dual ℝ U) :=
  Submodule.span ℝ {l | ∃ x ∈ B, ∃ y ∈ B, l = (T.T x).flip y}

def second : Submodule ℝ (Dual ℝ U) :=
  Submodule.span ℝ {l | ∃ x ∈ B, ∃ y, l = (T.T x).flip y}

def third : Submodule ℝ (Dual ℝ U) :=
  Submodule.span ℝ {l | ∃ x, ∃ y ∈ B, l = (T.T x).flip y}

def outer : Submodule ℝ (Dual ℝ U) :=
  Submodule.span ℝ {l | ∃ x, ∃ y ∈ B, l = (T.T.flip x).flip y}

def radical : Submodule ℝ U := T.comparison T.first

theorem mixed_row {x y : U} (hx : x ∈ B) (hy : y ∈ B) :
    (T.T x).flip y ∈ mixed T B :=
  Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

theorem second_row {x : U} (hx : x ∈ B) (y : U) : (T.T x).flip y ∈ second T B :=
  Submodule.subset_span ⟨x,hx,y,rfl⟩

theorem third_row (x : U) {y : U} (hy : y ∈ B) : (T.T x).flip y ∈ third T B :=
  Submodule.subset_span ⟨x,y,hy,rfl⟩

theorem outer_row (x : U) {y : U} (hy : y ∈ B) : (T.T.flip x).flip y ∈ outer T B :=
  Submodule.subset_span ⟨x,y,hy,rfl⟩

theorem mixed_le_second : mixed T B ≤ second T B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,_,rfl⟩
  exact second_row T B hx y

theorem mixed_le_third : mixed T B ≤ third T B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,_,y,hy,rfl⟩
  exact third_row T B x hy

theorem first_le_radical : T.first ≤ radical T :=
  fun _ hx y z _ => T.mem_first.mp hx y z

end QINilpotent.PaperI.Traces
