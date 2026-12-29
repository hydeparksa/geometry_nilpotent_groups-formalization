module

public import QINilpotent.PaperI.MovingZoom.Dense

/-! The Pansu zoom of an ordinary cone map is itself the limit of rebased quasi-isometries at the product scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)

open TopologicalSpace

variable (B : L ≃ M) (z : P.Point)

def PansuAt : Prop :=
  ∀ x : P.Point, Tendsto (fun r : ℝ => ((graded Q).δ r).symm
    ((points P Q B z)⁻¹ * points P Q B (z * (graded P).δ r x))) (𝓝[>] 0) (𝓝 (Φ.hom x))

noncomputable def zoom (Q : Split D) (r : ℝ) (x : L) :=
  Q.dil r⁻¹ (Q.prod 0 (-(B z.log)) (B (P.prod 0 z.log (P.dil r x))))

variable {B z Φ}

theorem PansuAt.limit (h : PansuAt Φ B z) (x : L) :
    Tendsto (fun r => zoom B z Q r x) (𝓝[>] 0) (𝓝 (Φ.map x)) := by
  refine ((Q.coord.symm.continuous.tendsto _).comp (h (P.chart.exp x))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  simp only [Function.comp_apply,graded,dite_eq_left pos]
  rfl

variable {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    {F : I → G → H} {A J : ℝ≥0} (h : Cone P Q l t F A J B)

include ht h

theorem at_fixed_zoom (z : P.Point) (r : ℝ) (x : L) :
    Tendsto (fun i => logAt Q ((t i)⁻¹*r) (rebased (F i) (Cocycle.arg P (t i) z.log)
      (e.exp (P.dil ((t i)⁻¹*r) x)))) l (𝓝 (zoom B z Q r x)) := by
  have a := views_arg ht P z.log
  have b := views_arg ht P (P.dil r x)
  have f := (h.map a).inverse.mul ht (h.map (a.mul ht b))
  have g := ((Q.dil r⁻¹).continuous_of_finiteDimensional.tendsto _).comp f
  simpa only [Function.comp_def,Cocycle.arg,rebased,zoom,logAt,mul_inv_rev,inv_inv,
    Q.dil_dil,P.dil_dil] using g

end QINilpotent.PaperI.Moving
