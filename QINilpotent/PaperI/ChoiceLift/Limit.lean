module

public import QINilpotent.PaperI.ChoiceLift.Formula

/-! A fixed splitting of the bracket gives the correction on every sequence. The discrepancy is evaluated on one cycle. -/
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
variable (hS : Stationary S) {c : ℕ} (C : CentralFiltration e c) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable (Λ : Dual ℝ (ℕ → ℝ))
variable (s : L →ₗ[ℝ] Chains L)
variable (hs : ∀ z, boundary e (s (boundary e z)) = boundary e z)
    (strong : S.Strong) (hc : Central N) (hv : Vanishes e (h.omega hS C.smooth hn V hP))
include hs strong hc hv

theorem full_limit (a b : L) (f : Dual ℝ H) :
    Tendsto (fun j => f (der (avg ψ) e a b ((full hS C.smooth h hn V s).field (P j)))) atTop
      (𝓝 (f (avg ψ (e.ad a b) - ⁅avg ψ a,avg ψ b⁆))) := by
  let z : Chains L := Finsupp.single (a,b) 1
  have cycle := hv (z - s (boundary e z)) (by rw [map_sub,hs,sub_self]) f
  have t := (h.cuteq_limit hS C hn V hP strong hc a b f).sub cycle
  rw [sub_zero] at t
  refine t.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  have mem (x : L) : ((read (h.omega hS C.smooth hn V hP j)).comp s) x ∈ third N :=
    read_mem (h.omega_third hS C.smooth hn V hP j) _
  rw [full_field hS C.smooth h hn V hP,map_sub (der _ _ _ _),der_central (avg ψ) hc _ mem,
    LinearMap.comp_apply,← map_sub,map_sub (read _),show boundary e z = _ from boundary_one (e := e) a b,
    show read (h.omega hS C.smooth hn V hP j) z = _ from read_one _ a b]
  congr 1
  abel

end QINilpotent.PaperI.Choices
