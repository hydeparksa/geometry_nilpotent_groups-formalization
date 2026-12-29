module

public import QINilpotent.PaperI.OrderedHidden.Local
public import QINilpotent.PaperI.OrderedPhysical.Data

/-! The physical subgroup estimates suffice for a trial on the three
letters. In particular only the second arm requires the full inner
subgroup bound. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry
open scoped Classical ENNReal
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} (C : CentralFiltration e c)
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D J : Subgroup G}
    (onD : e.matches D N) (onJ : e.matches J (N ⊓ T.first.comap P))
    (raw : ∀ l X, RayPower e (fun g p => size p (f l g)) X 1)
    (rates : Rates T D J (fun l g p => size p (f l g))) (rad : radical T = T.first)
    (W : Geometry.Free.Model (Fin 3 → ℝ) k)
    (v : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (X : Fin 3 → L) (le : c ≤ k)
    (hx : ∀ a, X a ∈ N) (j : ι) (hid : P (X 0) ∈ T.common) (square : P (X 2) = A.s j)

namespace Hidden
include onD onJ raw rates rad hx j hid square

theorem trial :
    let r := W.hom C le (v.constr ℝ X)
    let u := fun l g => f l (r g)
    ∃ t s, Trial A W.e (fun a => W.i (v a)) u t s := by
  intro r u
  obtain ⟨t,t₀,t₁,reg⟩ := rates.regular
  obtain ⟨s,s₀,s₁,pas⟩ := rates.passive
  rw [rad] at reg pas
  have act (a : Fin 3) (ha : a ≠ 1) : X a ∈ N ⊓ T.first.comap P := by
    refine ⟨hx _,?_⟩
    change P (X a) ∈ T.first
    have two : a = 0 ∨ a = 2 := by omega
    rcases two with rfl|rfl
    · exact T.common_le_first hid
    rw [square]
    exact A.s_mem _
  have show_ray (a : Fin 3) (l : Dual ℝ U) (d : ℝ) :
      Ray W.e u (W.i (v a)) l d ↔ RayPower e (fun g p => size p (f l g)) (X a) d :=
    power_on_letter C W v X le (w := fun g p => size p (f l g)) _
  refine ⟨t,s,fun l a => (show_ray a l 1).mpr (raw l _),t₁,s₀,s₁,?_,?_,?_⟩
  · exact fun l => (show_ray _ _ _).mpr
      ((reg _ (A.x_annihilates l)).ray onD (hx _) t₀)
  · exact fun a ha l => (show_ray _ _ _).mpr
      ((pas _ (A.x_annihilates l)).ray onJ (act a ha) s₀)
  exact fun a ha l b hb => (show_ray _ _ _).mpr
    ((rates.measured _ (A.p_annihilates l) b hb).ray onJ (act a ha) (by linarith))

end Hidden

end Ordered

end QINilpotent.PaperI
