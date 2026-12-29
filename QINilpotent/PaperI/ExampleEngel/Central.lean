module

public import QINilpotent.PaperI.ExampleEngel.Bracket
public import QINilpotent.PaperI.ScaleLayers.Series

/-! The lower central series and its two proper nonzero terms. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Scaling

noncomputable def C : CentralFiltration e 3 where
  smooth := smooth
  stage n := match n with
    | 0 => ⊤
    | 1 => second
    | 2 => third
    | _+3 => ⊥
  start := rfl
  stop := rfl
  nested := by
    intro i j h
    match i, j with
    | 0, _ => exact le_top
    | _+1, 0 => omega
    | 1, 1 => exact le_rfl
    | 1, 2 => exact inf_le_left
    | _+2, 1 => omega
    | 2, 2 => exact le_rfl
    | _+3, 2 => omega
    | _+1, _+3 => exact bot_le
  lower := by
    intro x n y hy
    match n with
    | 0 => exact ad_second _ _
    | 1 => exact ad_third _ hy
    | 2 => exact ad_zero _ hy
    | _+3 => have hz : y = 0 := hy; simp [hz]

theorem series_second : series C 1 = second := by
  refine le_antisymm ?_ ?_
  · rw [series_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,_,rfl⟩
    exact ad_second _ _
  have hw : W ∈ series C 1 := XY ▸ (intrinsic C).lower X (show Y ∈ series C 0 from trivial)
  have hz : Z ∈ series C 1 := AB ▸ (intrinsic C).lower A (show B ∈ series C 0 from trivial)
  intro x hx
  have eq : x = x.2.1 • W + x.2.2 • Z := by
    ext <;> simp [W,Z,(mem_second _).mp hx]
  rw [eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ hz)

theorem series_third : series C 2 = third := by
  refine le_antisymm ?_ ?_
  · rw [series_succ,series_second]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hy,rfl⟩
    exact ad_third _ hy
  have hw : W ∈ series C 1 := series_second.symm ▸ (show W ∈ second from rfl)
  have hz : Z ∈ series C 2 := XW ▸ (intrinsic C).lower X hw
  intro x hx
  obtain ⟨h₁,h₂⟩ := (mem_third x).mp hx
  have eq : x = x.2.2 • Z := by ext <;> simp [Z,h₁,h₂]
  rw [eq]
  exact Submodule.smul_mem _ _ hz

end QINilpotent.PaperI.Examples.Engel
