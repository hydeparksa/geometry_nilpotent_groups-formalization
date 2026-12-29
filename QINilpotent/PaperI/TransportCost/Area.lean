module

public import QINilpotent.PaperI.TransportCost.Covariance

/-! The conditional area as a bilinear map on the subspaces of readings and directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)} {cost : Dual ℝ U → ℝ → Prop}
open Detection
variable [FiniteDimensional ℝ U] {A : Submodule ℝ U} {D : Submodule ℝ L}
    {T : Triple U ℝ} {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {area : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ}

def IsArea (S : Action G (Hilbert μ)) (J : Subgroup G) [J.Normal] (T : Triple U ℝ)
    (F : L →ₗ[ℝ] Values U (Hilbert μ)) (u : ℕ → Values U (Hilbert μ))
    (area : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ) : Prop :=
  ∀ i Y, Good (area i Y) ∧ Tendsto
    (fun n => Q S J (bi (T.T i) (u n) (F Y))) atTop (𝓝 (area i Y))

include P strong law in
theorem area_exists (mem : ∀ Y ∈ D, ∀ t : ℝ, e.exp (t • Y) ∈ J)
    (win : ∀ Y ∈ D, Windows e S Y (F Y) cost u)
    (short : ∀ i ∈ A, T.T i ∈ shortPairs cost) :
    ∃ area : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ, IsArea S J T F u area := by
  have hw (Y : D) := win Y Y.property
  have hx (n : ℕ) := (hw 0).terms n
  have h (i : A) (Y : D) : ∃ w, Good w ∧
      Tendsto (fun n => Q S J (bi (T.T i) (u n) (F Y))) atTop (𝓝 w) := by
    obtain ⟨w,j,l⟩ := (hw Y).limit P strong law (mem Y Y.property) (short _ i.property)
    exact ⟨w,j,l _ (hw Y)⟩
  choose a ha using h
  have ht (i : A) (Y : D) := (ha i Y).2
  let b (i : A) : D →ₗ[ℝ] Hilbert μ := {
    toFun := a i
    map_add' Y Z := by
      apply tendsto_nhds_unique (ht _ _)
      refine ((ht i Y).add (ht i Z)).congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [Submodule.coe_add,map_add F,bi_right_add (hx n) (hw Y).good (hw Z).good,map_add]
    map_smul' t Y := by
      apply tendsto_nhds_unique (ht _ _)
      refine ((ht i Y).const_smul t).congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [Submodule.coe_smul_of_tower,map_smul F,bi_right_smul (hx n) (hw Y).good,map_smul] }
  refine ⟨{ toFun := b, map_add' := ?_, map_smul' := ?_ },ha⟩
  · intro i j
    apply LinearMap.ext
    intro Y
    apply tendsto_nhds_unique (ht (i+j) Y)
    refine ((ht i Y).add (ht j Y)).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [Submodule.coe_add,map_add T.T,bi_add (hx n) (hw Y).good,map_add]
  · intro t i
    apply LinearMap.ext
    intro Y
    apply tendsto_nhds_unique (ht (t • i) Y)
    refine ((ht i Y).const_smul t).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [Submodule.coe_smul_of_tower,map_smul T.T,bi_smul (hx n) (hw Y).good,map_smul]

end QINilpotent.PaperI.Transport
