module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Group

/-! Infinitesimal inverse pullback and the commutator identity. -/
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

noncomputable abbrev dAct (m : X ∈ algebraC (fullGroup H.horizontal)) (n q : ℕ) :=
  -act m n q

theorem dAct_realise (R : Cohomology H n q M) (P : Gauge H n)
    (m : X ∈ algebraC (fullGroup H.horizontal)) (l : Dual ℂ (Vec M)) :
    dAct m n q (realise R P l) = realise R P (-(l.comp (dm R X))) := by
  rw [dAct,LinearMap.neg_apply,act_realise,map_neg]

theorem dAct_comm (p : PolarGroup (fullGroup H.horizontal))
    (m : X ∈ semisimpleC (fullGroup H.horizontal)) (r : Y ∈ semisimpleC (fullGroup H.horizontal))
    (z : Classes H 0 n q) :
    dAct (mem_algebra (closed_full H) (semi_br (closed_full H) m r)) n q z =
      dAct (mem_algebra (closed_full H) m) n q (dAct (mem_algebra (closed_full H) r) n q z) -
      dAct (mem_algebra (closed_full H) r) n q (dAct (mem_algebra (closed_full H) m) n q z) := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p n q
  obtain ⟨P⟩ := projection p (kernel_stable H n)
  obtain ⟨l,rfl⟩ := (realise R P).surjective z
  rw [dAct_realise,dAct_realise,dAct_realise,dAct_realise,dAct_realise,← map_sub]
  apply congrArg (realise R P)
  apply LinearMap.ext
  intro u
  have t : dm R X (dm R Y u) = dm R Y (dm R X u) + dm R (comm V X Y) u :=
    (diffM (closed_full H) R.ρ).leibnizC (mem_algebra (closed_full H) m)
      (mem_algebra (closed_full H) r) u
  simp only [LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.sub_apply,neg_neg,t,map_add]
  abel

def Moves (S : Submodule ℂ (Classes H 0 n q)) :=
  ∃ X, ∃ t : X ∈ semisimpleC (fullGroup H.horizontal), ∃ z ∈ S,
    dAct (mem_algebra (closed_full H) t) n q z ≠ 0

theorem moves_iff : Moves S ↔ Cohom.Moves S := by
  simp only [Moves,Cohom.Moves,dAct,LinearMap.neg_apply,ne_eq,neg_eq_zero]

noncomputable abbrev axis (K : ChamberC H ι) (n q : ℕ) (j : ι) := dAct (K.in_alg j) n q

theorem axis_eq (p : PolarGroup (fullGroup H.horizontal)) (K : ChamberC H ι) (n q : ℕ) :
    axis K n q = Cohom.axis K.opposite n q := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p n q
  obtain ⟨P⟩ := projection p (kernel_stable H n)
  apply funext
  intro j
  apply LinearMap.ext
  intro z
  obtain ⟨l,rfl⟩ := (realise R P).surjective z
  rw [axis,dAct_realise,Cohom.axis,act_realise,ChamberC.opposite_axis,map_neg (dm R),
    LinearMap.comp_neg]

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
