module

public import QINilpotent.PaperI.PowerPhysical.Identify

/-! The joint windows descend to the original action and have the actual physical velocities. The high pairing remains on the free list as required. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe u
variable {Ω L : Type u} {G U Z ι κ A B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group A] [MetricSpace A]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {a : ExpChart A B}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {Y : ι → B}
    {x : ι → U} {t : Triple U Z} {r : A →* G} {w : ι → ℚ}
    {η : Dual ℝ U → L →ₗ[ℝ] Hilbert μ} (hS : S.Strong) (hr : Continuous r)
    [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] [IsTopologicalGroup A]
    [FiniteDimensional ℝ B] [MeasurableSpace A] [BorelSpace A] {ν : Measure A}
    [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace B] [BorelSpace B] (hν : IsAddHaarMeasure (ν.map a.exp.symm))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] B} {δ : Dilations A} {c : ℕ} (H : Stratified a δ i c)
    (J : Substitution H) [Fintype ι] (v : Basis ι ℝ V) {σ : DyadicLaw A}
    (phys : ∀ j, ∀ b : ℝ, r (a.exp (b • i (v j))) = e.exp (b • X j))
    [FiniteDimensional ℝ U] [Fintype κ] [FiniteDimensional ℝ Z]
    {f : Flag.Frame t κ} {D : Submodule ℝ U} {γ : ℝ}

include hS hr hν H J phys
theorem Measured.squares
    (M : Measured (action S r) a (fun j => i (v j)) x t
      (fun l g => Scalar.integral e S (η l) (r g)))
    (h : Marks f x w)
    (raw : RawRows a (fun j => i (v j)) (fun l g => Scalar.integral e S (η l) (r g)))
    (off : TwoSlow t D) (hg : γ ∈ Ico (0:ℝ) 1)
    (imp : Improved a (fun j => i (v j)) (fun l g => Scalar.integral e S (η l) (r g)) D γ)
    (list : Letters σ a (fun j => i (v j)) (fun j => (w j:ℝ) + 1/2)) :
    ListSquares e S X w η f a r σ ν := by
  intro k
  constructor
  · have hh := M.endpoint_high H v J h raw off hg imp hν list 0 k
    rw [physical_row hS hr (M.sys 0)] at hh
    exact ⟨_,hh⟩
  obtain ⟨p,hp⟩ := M.endpoint_windows H v J h raw off hg imp hν list 0 k
  refine ⟨p,fun j hj => ?_⟩
  obtain ⟨z,hz⟩ := hp j hj
  rw [physical_speed hS phys (M.sys 0)] at hz
  exact ⟨z,(return_window_iff (T := S) (phys j)).mp hz⟩

end QINilpotent.PaperI.Powers
