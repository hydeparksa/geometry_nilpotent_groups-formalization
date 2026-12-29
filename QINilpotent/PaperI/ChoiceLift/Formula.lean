module

public import QINilpotent.PaperI.ChoiceLift.Fields

/-! The entry evaluated before extension, its projection to the second layer and its horizontal formula. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable (Λ : Dual ℝ (ℕ → ℝ))
variable (s : L →ₗ[ℝ] Chains L)

theorem full_field (j : ℕ) :
    (full hS law h hn V s).field (P j) =
      h.approx hS law hn V hP j - (read (h.omega hS law hn V hP j)).comp s := by
  have eq : errorAt hS law h hn V (P j) = h.omega hS law hn V hP j := by
    funext a b
    dsimp only [errorAt,liftAt,MC.omega,MC.lifted]
    rw [agree law _ hP (h.solves hS law hn V hP)]
  dsimp only [full,horizontal,liftAt,gradAt,MC.approx,MC.grad,MC.lifted]
  rw [eq]
  rw [agree law _ hP (h.solves hS law hn V hP)]

include hP

theorem full_second (j : ℕ) (a : L) :
    (full hS law h hn V s).field (P j) a ∈ second N := by
  rw [full_field hS law h hn V hP,LinearMap.sub_apply,LinearMap.comp_apply]
  exact (second N).sub_mem (h.approx_second hS law hn V hP j a)
    (third_le N (read_mem (h.omega_third hS law hn V hP j) (s a)))

omit [FiniteDimensional ℝ W] in
theorem full_projection (j : ℕ) (a : L) :
    T.p ((full hS law h hn V s).field (P j) a) = h.correction hS law hn V T hP j a := by
  rw [full_field hS law h hn V hP,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
    T.kill _ (read_mem (h.omega_third hS law hn V hP j) (s a)),sub_zero,
    h.approx_projection hS law hn V T hP]

theorem horlift (a : L) (ha : s a = 0) (l : Dual ℝ H) :
    l ((full hS law h hn V s).value P Λ a) = l (avg ψ a) +
      Λ (fun j => l (h.approx hS law hn V hP j a)) := by
  have be := (full hS law h hn V s).eval P Λ (l.comp (LinearMap.applyₗ a))
  refine be.trans (congrArg (l (avg ψ a) + ·) (congrArg Λ (funext fun j => ?_)))
  change l ((full hS law h hn V s).field (P j) a) = _
  rw [full_field hS law h hn V hP,LinearMap.sub_apply,LinearMap.comp_apply,ha,map_zero,sub_zero]

omit [FiniteDimensional ℝ W] in
theorem full_matches
    (mem : ∀ a, (full hS law h hn V s).value P Λ a - avg ψ a ∈ second N) :
    h.Matches hS law hn V T hP Λ ((full hS law h hn V s).value P Λ) := by
  refine fun a => ⟨mem a,fun l => ?_⟩
  let m := (l.comp T.p).comp (LinearMap.applyₗ (R := ℝ) (M₂ := H) a)
  have he := (full hS law h hn V s).eval P Λ m
  rw [map_sub,map_sub,sub_eq_iff_eq_add']
  refine he.trans ?_
  refine congrArg (l (T.p (avg ψ a)) + ·) (congrArg Λ (funext fun j => ?_))
  exact congrArg l (full_projection hS law h hn V T hP s j a)

end QINilpotent.PaperI.Choices
