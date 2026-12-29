module

public import QINilpotent.PaperI.GaugeVelocity.Derivative

/-! Assembling directional representatives into a linear field. -/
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
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

omit [FiniteDimensional ℝ M] in
theorem field_smul {p : Values M (Hilbert μ)} {x : Ω → M} (h : Realises p x) (t : ℝ) :
    Realises (t • p) (fun ω => t • x ω) := by
  intro l
  filter_upwards [h l,Lp.coeFn_smul t (p l)] with ω e g
  rw [LinearMap.smul_apply,g,Pi.smul_apply,e,map_smul]

theorem fields {x : L → Ω → M} (m : ∀ a, HasMoments μ (x a))
    (h : ∀ a b, x (a+b) =ᵐ[μ] fun ω => x a ω + x b ω)
    (k : ∀ (t : ℝ) a, x (t • a) =ᵐ[μ] fun ω => t • x a ω) :
    ∃! p : L →ₗ[ℝ] Values M (Hilbert μ), ∀ a, Realises (p a) (x a) := by
  choose p hp using fun a => (realise (x a)
    (fun l => (m a).linear l 2 (by simp))).exists
  let q : L →ₗ[ℝ] Values M (Hilbert μ) := {
    toFun := p
    map_add' := fun a b => ((hp _).congr (h a b)).eq ((hp a).add (hp b))
    map_smul' := fun t a => ((hp _).congr (k t a)).eq (field_smul (hp a) t) }
  exact ⟨q,hp,fun w hw => LinearMap.ext fun a => (hw a).eq (hp a)⟩

theorem rep_sum (p : L →ₗ[ℝ] Values M (Hilbert μ)) (a b : L) :
    rep (p (a+b)) =ᵐ[μ] fun ω => rep (p a) ω + rep (p b) ω := by
  rw [map_add]
  exact (rep_real _).unique ((rep_real _).add (rep_real _))

theorem rep_scale (p : L →ₗ[ℝ] Values M (Hilbert μ)) (t : ℝ) (a : L) :
    rep (p (t • a)) =ᵐ[μ] fun ω => t • rep (p a) ω := by
  rw [map_smul]
  exact (rep_real _).unique (field_smul (rep_real _) t)

end QINilpotent.PaperI.Scaling
