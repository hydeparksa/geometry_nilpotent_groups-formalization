module

public import QINilpotent.PaperI.UpperReturn.Pullback
public import QINilpotent.PaperI.KernelCubic.Parts

/-! From a strict bound on physical prices to both the box and fresh estimates. -/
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
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {X : Axis ι κ Λ → L}
    {P : Plan A τ κ Λ} {δ q d s : ℝ} {S : Action G (Hilbert μ)}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [Fintype κ] [Fintype Λ]
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {σ : DyadicLaw G} (sys : Comparison S e (fun j => i (v j)) P.mark T τ u)
    (raw : RawRows e (fun j => i (v j)) u)
    (list : Letters σ e (fun j => i (v j)) (scale δ q))
    (W : Trial P (infima e (fun j => i (v j)) u) δ q d)
variable {l : Dual ℝ U}
include H sys raw list

omit H sys [IsTopologicalGroup G] [FiniteDimensional ℝ L] [Fintype κ] [Fintype Λ]
    [Fintype ι] [DecidableEq ι] in
theorem of_below (h : Below (infima e (fun j => i (v j)) u) δ q l s) (j : Axis ι κ Λ) :
    Ray e u (i (v j)) l (s / scale δ q j) :=
  (Loops.ray_height zero_le_one (raw l j)).above ((lt_div_iff₀' (list.positive j)).mpr (h j))

omit raw in
theorem of_all_rays (j : Axis ι κ Λ)
    (b : ∀ k, Ray e sys.R.row (i (v k)) l (s / scale δ q k)) :
    RowBound sys.R e σ (i (v j)) (scale δ q j) l s where
  box := sys.row_box H v list l fun k =>
    ⟨_,(mul_div_cancel₀ _ (list.positive k).ne').le,by rw [← sys.rows l]; exact b k⟩
  ray := b j

omit H [IsTopologicalGroup G] [FiniteDimensional ℝ L] [Fintype κ] [Fintype Λ] in
theorem below_in (h : Below (infima e (fun j => i (v j)) u) δ q l s) (j : Axis ι κ Λ) :
    l ∈ raySpace sys.R e (i (v j)) (s / scale δ q j) := by
  change Ray e sys.R.row (i (v j)) l _
  rw [funext sys.rows]
  exact of_below v raw list h j

theorem of_price (h : Below (infima e (fun j => i (v j)) u) δ q l s) (j : Axis ι κ Λ) :
    RowBound sys.R e σ (i (v j)) (scale δ q j) l s :=
  of_all_rays H v sys list j (below_in v sys raw list h)

omit H sys raw list [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype Λ]
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem Below.raise {r : Dual ℝ U → Axis ι κ Λ → ℝ} {a : ℝ} (h : Below r δ q l a)
    (le : a ≤ s) : Below r δ q l s := fun j => (h j).trans_le le

end QINilpotent.PaperI.Upper
