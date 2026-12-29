module

public import QINilpotent.PaperI.Attainment.Unique

/-! Test attainment using the velocities of the adjusted logarithmic cocycle. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}

noncomputable def adjust (F : Cocycle μ G d) (x : Ω → M) (g : G) (ω : Ω) : M :=
  changeLog d (x ω,F.b g ω,x (F.shift g ω))

def Twisted (F : Cocycle μ G d) (e : ExpChart G L) (x : Ω → M)
    (α : L →ₗ[ℝ] Values M (Hilbert μ)) :=
  ∀ a, Rate μ (fun t => F.adjust x (e.exp (t • a))) (fun _ => 0) (rep (α a))

def Concentrated (N : Submodule ℝ M) (α : L →ₗ[ℝ] Values M (Hilbert μ)) :=
  ∀ a, ∀ᵐ ω ∂μ, rep (α a) ω - mean μ (α a) ∈ N

def Attained (F : Cocycle μ G d) (e : ExpChart G L) (S : Action G (Hilbert μ))
    (N : Submodule ℝ M) :=
  ∃ (r : F.Acts S) (x : Ω → M) (α : L →ₗ[ℝ] Values M (Hilbert μ)),
    Gauge e r.spatial x ∧ F.Twisted e x α ∧ Concentrated N α

omit [IsTopologicalGroup H] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Twisted.unique (s : F.Twisted e x α) (t : F.Twisted e x β) : α = β := by
  apply LinearMap.ext
  intro a
  exact ((rep_real _).congr ((s a).unique (t a))).eq (rep_real _)

omit [IsProbabilityMeasure μ] [IsTopologicalGroup H] [IsTopologicalGroup G]
    [FiniteDimensional ℝ L] [TopologicalSpace G] [FiniteDimensional ℝ M] in
theorem adjust_congr (F : Cocycle μ G d) (j : x =ᵐ[μ] y) (g : G) :
    F.adjust x g =ᵐ[μ] F.adjust y g := by
  filter_upwards [j,(F.mp g).quasiMeasurePreserving.ae_eq_comp j] with ω h k
  simp only [Function.comp_apply] at k
  simp only [adjust,h,k]

omit [IsProbabilityMeasure μ] [IsTopologicalGroup H] [IsTopologicalGroup G]
    [FiniteDimensional ℝ L] in
theorem Twisted.congr (s : F.Twisted e x α) (j : x =ᵐ[μ] y) : F.Twisted e y α :=
  fun a => (s a).congr (fun _ => F.adjust_congr j _) (ae_eq_refl _) (ae_eq_refl _)

end Cocycle

end QINilpotent.PaperI.Scaling
