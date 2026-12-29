module

public import QINilpotent.PaperI.ChoiceTuple.Theorem
public import QINilpotent.PaperI.Compatible.Matches
public import QINilpotent.PaperI.MarkSmall.Original

/-! The intrinsic second map is an entry with values in the quotient by the third term. -/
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

noncomputable def increase : Entry e S (L →ₗ[ℝ] W) :=
  ⟨0,fun M => K (beta V T) M (primitive law (h.eta_closed hS law hn V) M) (eta V.p ψ),
    (compatibility law (h.eta_closed hS law hn V)).correction _ _⟩

omit [FiniteDimensional ℝ W] in
theorem increase_field (j : ℕ) :
    (increase hS law h hn V T).field (P j) = h.correction hS law hn V T hP j := by
  dsimp only [increase,MC.correction]
  rw [agree law _ hP (h.solves hS law hn V hP)]

include hP in
theorem increase_value (a : L) (l : Dual ℝ W) :
    l ((increase hS law h hn V T).value P Λ a) =
      Λ (fun j => l (h.correction hS law hn V T hP j a)) := by
  let b := l.comp (LinearMap.applyₗ (R := ℝ) (M₂ := W) a)
  have he := (increase hS law h hn V T).eval P Λ b
  simp only [increase_field hS law h hn V T hP] at he
  rw [show (increase hS law h hn V T).constant = 0 from rfl,map_zero,zero_add] at he
  exact he

noncomputable def intrinsic : Entry e S (L →ₗ[ℝ] H ⧸ third N) :=
  let π := (third N).mkQ.toLinearMap
  let d := (increase hS law h hn V T).map (LinearMap.compRight ℝ (π.comp T.s))
  ⟨π.comp (avg ψ),d.field,d.readable⟩

theorem intrinsic_value (a : L) :
    (intrinsic hS law h hn V T).value P Λ a =
      (third N).mkQ (avg ψ a + T.s ((increase hS law h hn V T).value P Λ a)) := by
  let π := (third N).mkQ.toLinearMap
  let p := LinearMap.compRight (M := L) ℝ (π.comp T.s)
  have eq := (increase hS law h hn V T).natural P Λ p
  have z : ((increase hS law h hn V T).map p).constant = 0 := map_zero p
  conv_rhs at eq => rw [Entry.value,z,zero_add]
  rw [map_add]
  exact congrArg (π (avg ψ a) + ·) (LinearMap.congr_fun eq.symm a)

theorem intrinsic_iff (B : L →ₗ[ℝ] H) :
    h.Matches hS law hn V T hP Λ B ↔
      (third N).mkQ.toLinearMap.comp B = (intrinsic hS law h hn V T).value P Λ := by
  rw [h.matches_iff hS law hn V T hP Λ (increase_value hS law h hn V T hP Λ)]
  rw [LinearMap.ext_iff]
  simp only [intrinsic_value,LinearMap.comp_apply,LieHom.coe_toLinearMap]

end QINilpotent.PaperI.Choices
