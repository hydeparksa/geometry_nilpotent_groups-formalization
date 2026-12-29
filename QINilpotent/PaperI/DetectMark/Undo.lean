module

public import QINilpotent.PaperI.DetectRays.Impossible
public import QINilpotent.PaperI.FreeModel.Substitution

/-! The graded limit of a gauged map is also the limit of the original map. The two endpoints disappear even when the group parameter varies. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable {F : Cocycle μ G d} (Q : Split D) (r : F.Acts S) {z : Values M (Hilbert μ)}
    (hz : PolyMoments μ (rep z)) (h : (r.change Q hz.all).Marked e S θ)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
variable (P : Split C)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem zero_dilation {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝 0))
    {u : Ω → M} (hu : HasMoments μ u) :
    MomentLimit μ l (fun i ω => Q.dil (t i) (u ω)) 0 := by
  have hp : PolynomialMap (fun x : ℝ × M => Q.dil x.1 x.2) :=
    Q.poly_dil (.linear (LinearMap.fst ℝ ℝ M)) (.linear (LinearMap.snd ℝ ℝ M))
  have hs := ((Approaches.deterministic ht).pair (Approaches.fixed hu)).poly hp
  simpa only [Q.dil_zero,sub_zero] using hs.error

omit [FiniteDimensional ℝ L] in
theorem undo_limit {φ : L → M} (lim : (r.change Q hz.all).Limit P Q φ) :
    F.Limit P Q φ := by
  constructor
  intro x
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
  let t (i : ℕ × L) := dy i.1
  let y (i : ℕ × L) := Cocycle.arg P (t i) i.2
  have ht : Tendsto t l (𝓝 0) := dy_small.comp tendsto_fst
  have a := zero_dilation D Q ht hz.all
  have hneg : HasMoments μ (fun ω => -rep z ω) := fun p hp => (hz.all p hp).neg
  have b := (zero_dilation D Q ht hneg).shift (σ := fun i => F.shift (y i)) (fun _ => F.mp _)
  have f : MomentLimit μ l (fun i => (r.change Q hz.all).scaled P Q (t i) i.2) (φ x) :=
    lim.atPoint x
  have u := ((MomentLimit.deterministic ht).pair (a.pair f)).poly Q.polynomial
  have w := ((MomentLimit.deterministic ht).pair (u.pair b)).poly Q.polynomial
  simp only [Q.prod_left,Q.prod_right] at w
  apply w.congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_
  have ne : t i ≠ 0 := (dy_pos _).ne'
  change Q.prod (t i) (Q.prod (t i) (Q.dil (t i) (rep z ω))
    (Q.dil (t i) ((r.change Q hz.all).b (y i) ω)))
    (Q.dil (t i) (-rep z (F.shift (y i) ω))) = Q.dil (t i) (F.b (y i) ω)
  rw [Q.prod_scale ne,Q.prod_scale ne]
  congr 1
  apply d.exp.injective
  simp only [ExpChart.product,d.exp.apply_symm_apply,d.neg,Cocycle.Acts.change,change_exp]
  group

end QINilpotent.PaperI.Geometry
