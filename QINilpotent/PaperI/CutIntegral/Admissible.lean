module

public import QINilpotent.PaperI.CutIntegral.Increment

/-! The scalar cut property and its construction. Later arguments allow any sequence with these properties. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
variable [CompleteSpace E]

structure Admissible (e : ExpChart G L) (M : Space S) : Prop where
  free : M.W ≤ (Space.fixed S ⊤).Wᗮ
  solve : ∀ α : L →ₗ[ℝ] E, Scalar.Closed S e α →
    ∃ p ∈ M.W, ∀ a, S.HasD e a p (M.P (α a))

structure Common (e : ExpChart G L) (P : ℕ → Space S) : Prop where
  cut : ∀ j, Admissible e (P j)
  strong : ∀ x, Tendsto (fun j => (P j).P x) atTop (𝓝 (x - (Space.fixed S ⊤).P x))

variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c) (hS : S.Strong)
include C hS

theorem scalar_cut [SecondCountableTopology G] (j : ℕ) :
    Admissible e (Tower.R S j).perp := by
  let _ := nilpotent C
  refine ⟨Submodule.orthogonal_le (Tower.fixed_le S j), ?_⟩
  intro α h
  let ρ : G →* Module.End ℝ ℝ := 1
  let d : G → ℝ →ₗ[ℝ] E := fun g => LinearMap.toSpanSingleton ℝ E (Scalar.integral e S α g)
  have hc : Twist.Cocycle S ρ d := by
    intro g k
    apply LinearMap.ext
    intro x
    change x • Scalar.integral e S α (g*k) =
      x • Scalar.integral e S α g + S.T g (x • Scalar.integral e S α k)
    rw [Scalar.cocycle C hS h,smul_add,map_smul (S.T _)]
  have hu : Twist.Unipotent ρ := fun g => by
    change IsNilpotent ((1 : Module.End ℝ ℝ) - 1)
    rw [sub_self]
    exact ⟨1,pow_one _⟩
  obtain ⟨p,hp,he⟩ := Twist.on_cut hu hc j
  refine ⟨p 1,hp _,fun a => ?_⟩
  let M := (Tower.R S j).perp
  have hh (g : G) : S.T g (p 1) = M.P (Scalar.integral e S α g) + p 1 := by
    have hh := he g 1
    change S.T g (p 1) - p 1 = M.P ((1:ℝ) • Scalar.integral e S α g) at hh
    rw [one_smul] at hh
    exact sub_eq_iff_eq_add.mp hh
  unfold Action.HasD
  simp_rw [hh]
  exact (M.P.hasFDerivAt.comp_hasDerivAt 0 (Scalar.derivative hS a)).add_const _

theorem exists_common : ∃ P : ℕ → Space S, Common e P := by
  let _ := nilpotent C
  let _ := e.exp.symm.secondCountableTopology
  exact ⟨fun j => (Tower.R S j).perp,scalar_cut C hS,Tower.strong_cut S hS⟩

end QINilpotent.PaperI.Cuts
