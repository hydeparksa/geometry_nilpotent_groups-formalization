module

public import QINilpotent.PaperII.SymbolCohomologyCriterion.Hopf
public import QINilpotent.PaperII.SymbolComplexDuality.Transport

/-! The left action of the full graded group by inverse pullback. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ δ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}

variable {z : Classes H 0 n q}
namespace Inverse

noncomputable abbrev pull (a : fullGroup H.horizontal) (n q : ℕ) :=
  pullback (mem_operators.mpr (a⁻¹).property) n q

theorem pull_realise (R : Cohomology H n q M) (P : Gauge H n)
    (a : fullGroup H.horizontal) (l : Dual ℂ (Vec M)) :
    pull a n q (realise R P l) =
      realise R P (l.comp (base (actM R.ρ (operator (a⁻¹).val)))) :=
  pullback_realise R P _ l

theorem pull_one (p : PolarGroup (fullGroup H.horizontal)) (z : Classes H 0 n q) :
    pull (H := H) 1 n q z = z := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p n q
  obtain ⟨P⟩ := projection p (kernel_stable H n)
  obtain ⟨l,rfl⟩ := (realise R P).surjective z
  rw [pull_realise,inv_one,Subgroup.coe_one,op_one,actM,R.ρ.one]
  apply congrArg (realise R P)
  exact base_ext (fun _ => rfl)

theorem pull_mul (p : PolarGroup (fullGroup H.horizontal))
    (a b : fullGroup H.horizontal) (z : Classes H 0 n q) :
    pull (a*b) n q z = pull a n q (pull b n q z) := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p n q
  obtain ⟨P⟩ := projection p (kernel_stable H n)
  obtain ⟨l,rfl⟩ := (realise R P).surjective z
  rw [pull_realise,pull_realise,pull_realise,mul_inv_rev,Subgroup.coe_mul,op_mul,actM,
    R.ρ.mul (mem_operators.mpr (b⁻¹).property) (mem_operators.mpr (a⁻¹).property)]
  apply congrArg (realise R P)
  exact base_ext (fun _ => rfl)

noncomputable def action (p : PolarGroup (fullGroup H.horizontal)) (n q : ℕ) :
    fullGroup H.horizontal →* End ℂ (Classes H 0 n q) where
  toFun a := pull a n q
  map_one' := LinearMap.ext (pull_one p)
  map_mul' a b := LinearMap.ext (pull_mul p a b)

def Stable (S : Submodule ℂ (Classes H 0 n q)) :=
  ∀ a : fullGroup H.horizontal, ∀ z ∈ S, pull a n q z ∈ S

theorem stable_iff : Stable S ↔ Cohom.Stable S := by
  constructor
  · intro h A m z t
    obtain ⟨a,r,rfl⟩ := m
    let b : fullGroup H.horizontal := ⟨a,r⟩
    have d := h b⁻¹ z t
    let U : fullGroup H.horizontal → Prop := fun v =>
      pullback (mem_operators.mpr v.property) n q z ∈ S
    exact (congrArg U (inv_inv b)).mp d
  exact fun h _ _ r => h _ _ r

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
