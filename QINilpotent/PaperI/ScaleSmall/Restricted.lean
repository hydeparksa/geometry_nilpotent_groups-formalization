module

public import QINilpotent.PaperI.ScaleSmall.Flows
public import QINilpotent.Common.Subchart

/-! Restriction of a central filtration and a spatial orthogonal action to an exponential subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
variable [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {α : L →ₗ[ℝ] Hilbert μ} (T : Spatial S) (strong : S.Strong) (ha : ∀ a, All (α a))
variable (red : ∀ a, α a ∈ (Space.fixed S ⊤).Wᗮ) [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c)

variable {N : Submodule ℝ L} {D : Subgroup G} (m : e.matches D N)

noncomputable def restrict : CentralFiltration (m.restrict C.smooth) c where
  smooth := m.restrict_smooth C.smooth
  stage j := (C.stage j).comap N.subtype
  start := by rw [C.start,Submodule.comap_top]
  stop := by
    rw [C.stop,Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  nested _ _ h := Submodule.comap_mono (C.nested h)
  lower := by
    intro x j y hy
    change ((m.restrict C.smooth).ad x y).val ∈ C.stage (j+1)
    rw [m.restrict_ad]
    exact C.lower _ hy

noncomputable def subgroup (S : Action G (Hilbert μ)) (D : Subgroup G) : Action D (Hilbert μ) where
  T := S.T.comp D.subtype
  iso g := S.iso g.val

noncomputable def Spatial.restrict (D : Subgroup G) : Spatial (subgroup S D) where
  shift g := T.shift g.val
  mp g := T.mp g.val
  apply g := T.apply g.val

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem strong_subgroup (D : Subgroup G) (h : S.Strong) : (subgroup S D).Strong :=
  fun x => (h x).comp continuous_subtypeVal

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] [TopologicalSpace G] in
theorem fixed_subgroup (S : Action G (Hilbert μ)) (D : Subgroup G) [D.Normal] :
    (Space.fixed (subgroup S D) ⊤).W = (Space.fixed S D).W := by
  ext x
  rw [Space.mem_fixed,Space.mem_fixed]
  exact ⟨fun h g hg => h ⟨g,hg⟩ (Subgroup.mem_top _),fun h g _ => h _ g.property⟩

omit [IsProbabilityMeasure μ] in
theorem integral_restrict (g : D) :
    Scalar.integral (m.restrict C.smooth) (subgroup S D) (α.comp N.subtype) g =
      Scalar.integral e S α g.val := rfl

end QINilpotent.PaperI.Scaling
