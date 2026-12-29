module

public import QINilpotent.PaperII.SymbolComplexTraceRoots.Strings
public import QINilpotent.PaperII.SymbolComplexCoordinates.Cone

/-! Distinct simple roots have nonpositive pairing, by the first coefficient of a root string. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E F J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup J] [Module ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace TraceRoots
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    {A' : Spectrum K.hor}

namespace RootPair

variable (f : RootPair K β)

noncomputable def scale := (2 : ℝ) / (traceForm V f.axis f.axis).re

theorem scale_pos (a : 0 < β K.dir) : 0 < f.scale := div_pos two_pos (f.positive a)

theorem low_weight (m : RealElement K X') :
    comm V X' f.low = -(traceForm V f.axis X').re • f.low := by
  rw [(f.acts m.mem).1,neg_smul,neg_smul,cast_smul,f.real.real m]

theorem high_weight (m : RealElement K X') :
    comm V X' f.high = (traceForm V f.axis X').re • f.high := by
  rw [(f.acts m.mem).2,cast_smul,f.real.real m]

theorem ladder (a : 0 < β K.dir) :
    Ladder (adjoint f.low) (adjoint (f.scale • f.high)) (adjoint (f.scale • f.axis)) := by
  have t : f.scale * (traceForm V f.axis f.axis).re = 2 := div_mul_cancel₀ _ (f.positive a).ne'
  apply string
  · rw [comm_scale]; rfl
  · rw [comm_scale,f.low_weight f.real,smul_smul,mul_neg,t]
  rw [scale_comm,comm_scale,f.high_weight f.real,
    smul_smul f.scale (traceForm V f.axis f.axis).re,t,smul_comm]

theorem simple_commute (p : PolarGroup (fullGroup H.horizontal))
    (g : RootPair K γ) (u : K.Simple β) (v : K.Simple γ) (e : β ≠ γ) :
    comm V f.high g.low = 0 := by
  by_contra n
  have t := f.up.bracket g.down
  rw [← sub_eq_add_neg] at t
  rcases lt_trichotomy ((β-γ) K.dir) 0 with l|l|l
  · exact v.2 _ u.1 _ (t.root l n) (by abel)
  · exact e (sub_eq_zero.mp (ChamberC.At.zero_of_neutral t l n))
  exact u.2 _ ⟨l,t.opposing p n⟩ _ v.1 (by abel)

theorem nonpos (p : PolarGroup (fullGroup H.horizontal)) (g : RootPair K γ)
    (u : K.Simple β) (v : K.Simple γ) (e : β ≠ γ) :
    (traceForm V g.axis f.axis).re ≤ 0 := by
  have h : adjoint (f.scale • f.axis) g.low =
      (f.scale * -(traceForm V g.axis f.axis).re) • g.low := by
    rw [adjoint_apply,comm_scale,g.low_weight f.real,smul_smul]
  have z : adjoint (f.scale • f.high) g.low = 0 := by
    rw [adjoint_apply,comm_scale,f.simple_commute p g u v e,smul_zero]
  have : FiniteDimensional ℝ (Vec (V →L[ℝ] V)) :=
    Module.Finite.trans ℂ (Vec (V →L[ℝ] V))
  obtain ⟨k,b,_⟩ := (f.ladder u.1.1).top h z g.low_ne
  by_contra! a
  exact (mul_neg_of_pos_of_neg (f.scale_pos u.1.1) (neg_neg_of_pos a)).not_ge
    (by rw [b];exact Nat.cast_nonneg _)

end RootPair

end TraceRoots

end SymbolComplex

end QINilpotent.PaperII
