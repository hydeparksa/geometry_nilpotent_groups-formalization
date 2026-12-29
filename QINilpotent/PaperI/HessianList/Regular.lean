module

public import QINilpotent.PaperI.HessianList.Setting

/-! Reference, velocity and comparison fields on a fixed list. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    {N : Submodule ℝ M} {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X : L}
variable (R : OnList μ G d N)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ M]

theorem OnList.vary_ref : Varies μ (fun g _ => R.ref g) := by
  intro g l
  exact ((Approaches.deterministic (μ := μ)
    ((d.exp.symm.continuous.comp R.cont).tendsto g)).linear l)

theorem OnList.vary_log [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D) (A : M →ₗ[ℝ] M) :
    Varies μ (fun g ω => comparison d A (R.ref g) (R.F.b g ω)) :=
  (R.vary_ref.pair R.log).poly (comparison_poly Q A)

noncomputable def asField {z : Ω → ℝ} (h : HasMoments μ z) : Hilbert μ :=
  (h 2 (by simp)).toLp z

omit [IsProbabilityMeasure μ] in
theorem asField_ae {z : Ω → ℝ} (h : HasMoments μ z) : ⇑(asField h) =ᵐ[μ] z :=
  MemLp.coeFn_toLp _

omit [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
theorem OnList.shift_field {z : Ω → ℝ} (h : HasMoments μ z) (g : G) :
    ⇑(R.S.T g (asField h)) =ᵐ[μ] fun ω => z (R.F.shift g ω) :=
  (R.acts g _).trans ((R.F.mp g).quasiMeasurePreserving.ae_eq_comp (asField_ae h))

theorem OnList.vary_shift {z : Ω → M} (h : HasMoments μ z) :
    Varies μ (fun g ω => z (R.F.shift g ω)) := by
  intro g l
  let x := asField (h.linear l)
  have hx : All x := (h.linear l).congr (asField_ae _).symm
  have hh : Areas.Regular (fun y => R.S.T y x) :=
    .of_continuous (R.strong x) fun _ => ⟨fun p => size p x, Eventually.of_forall
      fun _ => ⟨R.acts.spatial.all _ hx,fun p _ _ => (R.acts.spatial.size_eq _ _ p).le⟩⟩
  exact (hh g).congr (Eventually.of_forall fun y => R.shift_field (h.linear l) y)
    (R.shift_field (h.linear l) g)

theorem Direction.vary {R : OnList μ G d N} (I : Direction R e X) : Varies μ I.actual :=
  R.vary_shift I.moments.all

end QINilpotent.PaperI.Powers
