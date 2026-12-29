module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Criterion
public import QINilpotent.PaperII.SymbolComplexDuality.Positive

/-! Identification of homology with inverse-pullback cohomology after the negative-transpose twist. -/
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

variable {v : Vec M}

noncomputable def tensor (R : Cohomology H n q M) (P : Gauge H n) :
    Vec M ≃ₗ[ℂ] Classes H 0 n q :=
  (euclid M).flat.trans (realise R P)

theorem tensor_apply (R : Cohomology H n q M) (P : Gauge H n) (v : Vec M) :
    tensor R P v = realise R P ((euclid M).flat v) := rfl

theorem dAct_tensor (R : Cohomology H n q M) (P : Gauge H n)
    (m : X ∈ algebraC (fullGroup H.horizontal)) (v : Vec M) :
    dAct m n q (tensor R P v) = tensor R P (dm R (negTranspose V X) v) := by
  rw [tensor_apply,dAct_realise,tensor_apply]
  apply congrArg (realise R P)
  exact LinearMap.ext (fun u => (dm_twist R X v u).symm)

variable (p : PolarGroup (fullGroup H.horizontal))

theorem axis_tensor (R : Cohomology H n q M) (P : Gauge H n)
    (K : ChamberC H ι) (j : ι) (v : Vec M) :
    axis (K.transport p) n q j (tensor R P v) = tensor R P (K.modl R j v) := by
  rw [axis,dAct_tensor,ChamberC.transport_axis,negTranspose_negTranspose]

theorem tensor_eig (R : Cohomology H n q M) (P : Gauge H n) :
    Eig (axis (K.transport p) n q) θ (tensor R P v) ↔ Eig (K.modl R) θ v := by
  simp only [Eig,axis_tensor,← map_smul,(tensor R P).injective.eq_iff]

theorem tensor_high (R : Cohomology H n q M) (P : Gauge H n) :
    tensor R P v ∈ highestSpace (K.transport p) ⊤ θ ↔ K.Summit R θ v := by
  constructor
  · rintro ⟨_,u,t⟩
    refine ⟨(tensor_eig p R P).mp u,?_⟩
    intro γ X a h
    have d : (K.transport p).Positive (negTranspose V X) := by
      rw [ChamberC.transport_positive,negTranspose_negTranspose]
      exact a.positive h
    have b := t _ d
    rwa [dAct_tensor,negTranspose_negTranspose,map_eq_zero_iff _ (tensor R P).injective] at b
  intro t
  refine ⟨Submodule.mem_top,(tensor_eig p R P).mpr t.wt,fun X u => ?_⟩
  rw [dAct_tensor,map_eq_zero_iff _ (tensor R P).injective]
  exact ChamberC.positive_span ((ChamberC.transport_positive p).mp u) ((dm R).flip v).ker t.top

theorem transport_horizontal (a : Absolute H) (h : K.Highest μ ρ)
    (t : Eig K.hor μ u) (v : u ≠ 0) : Highest (K.transport p) μ ((euclid V).flat u) := by
  refine ⟨(map_ne_zero_iff _ (euclid V).flat.injective).mpr v,fun i => ?_,fun X d => ?_⟩
  · change horizontal H ((K.transport p).axis i) ((euclid V).flat u) = _
    rw [ChamberC.transport_axis,horizontal_flat,show dv H (K.axis i) u = _ from t i,map_smul]
  have z := h.annihilation a t ((ChamberC.transport_positive p).mp d)
  have w := horizontal_flat H (negTranspose V X) u
  rwa [negTranspose_negTranspose,z,map_zero] at w

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
