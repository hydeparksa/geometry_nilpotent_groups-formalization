module

public import QINilpotent.PaperI.Ambiguity.Criterion

/-! Apply the common value of the projected pairing on each active kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) {c : ℕ} (C : CentralFiltration e c) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {P' : ℕ → Space S} (hP' : Common e P')
    (Λ Λ' : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → Λ t = a)
    (correct' : ∀ t a, Tendsto t atTop (𝓝 a) → Λ' t = a)
    (strong : S.Strong) (hc : Central N)

def PowerTest (e : ExpChart G L) (S : Action G (Hilbert μ))
    (ψ : L →ₗ[ℝ] Values H (Hilbert μ)) (V : Piece N (second N) U) : Prop :=
  ∀ z ∈ third N, z ≠ 0 → ∃ (f : Dual ℝ H) (n : ℕ) (D : Diagonal V f n), f z ≠ 0 ∧
    ∀ (i : Fin n) (Y : L), Y ∈ FirstMap.inner (avg ψ) N → D.x i (V.p (avg ψ Y)) = 0 →
      RayPower e (errorSize V (D.x i) e S ψ) Y (1/4) ∧
      RayPower e (errorSize V (D.y i) e S ψ) Y (7/10)

include correct correct' strong hc
omit [FiniteDimensional ℝ W] in
theorem compare (test : PowerTest e S ψ V) :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ B B' : L ≃ₗ⁅ℝ⁆ H,
      h.Matches hS C.smooth hn V T hP Λ B.toLinearEquiv.toLinearMap →
      h.Matches hS C.smooth hn V T hP' Λ' B'.toLinearEquiv.toLinearMap →
      ∃! D : LieDerivation ℝ H H, Shear N B B' D := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ B B' b b'
  have onto : Function.Surjective (fun a => B a) := B.surjective
  refine criterion B B' V hc ?_ ?_
  · intro y
    obtain ⟨Y,rfl⟩ := onto y
    rw [delta_on]
    have hm := (second N).sub_mem (b' Y).1 (b Y).1
    rw [sub_sub_sub_cancel_right] at hm
    exact hm
  intro z hz hne
  obtain ⟨f,n,D,ne,powers⟩ := test z hz hne
  refine ⟨f,n,D,ne,fun i y hy eq => ?_⟩
  obtain ⟨Y,rfl⟩ := onto y
  have hm : B Y - avg ψ Y ∈ second N := (b Y).1
  have hy' : Y ∈ FirstMap.inner (avg ψ) N := by
    have mem := N.sub_mem hy (second_le N hm)
    rw [sub_sub_cancel] at mem
    exact mem
  have he := V.kill _ hm
  rw [map_sub,sub_eq_zero] at he
  rw [he] at eq
  obtain ⟨hx,hp⟩ := powers i Y hy' eq
  have h₁ := coefficient hS C.smooth h hn V T hP D hc i hy' strong hx hp Λ correct b
  have h₂ := coefficient hS C.smooth h hn V T hP' D hc i hy' strong hx hp Λ' correct' b'
  have hg := sub_eq_zero.mpr (h₂.trans h₁.symm)
  rw [← map_sub,sub_sub_sub_cancel_right] at hg
  rw [delta_on]
  exact hg

end QINilpotent.PaperI.Ambiguity
