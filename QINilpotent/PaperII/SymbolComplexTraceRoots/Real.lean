module

public import QINilpotent.PaperII.SymbolComplexTraceRoots.Diagonal

/-! Reality of the diagonal entries from real trace pairings with the axes. -/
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

structure RealElement (K : ChamberC H ι) (X : Vec (V →L[ℝ] V)) : Prop where
  mem : X ∈ K.cartan
  axis : ∀ t, (traceForm V X (K.axis t)).im = 0

namespace RealElement

theorem entry_im (h : RealElement K X') (f : Spectrum K.hor)
    (j : Fin (finrank ℂ (Vec V))) : (entry f j X').im = 0 := by
  let l := ∑ k, ((entry f k X').im : ℂ) • entry f k
  have ll (Y : Vec (V →L[ℝ] V)) : l Y = ∑ k, ((entry f k X').im : ℂ) * entry f k Y := by
    simp only [l,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have z : K.cartan ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change l (K.axis t) = 0
    rw [ll]
    have a := h.axis t
    rw [trace_diag f h.mem] at a
    simp only [Complex.im_sum,entry_axis,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add] at a
    simp only [entry_axis,← Complex.ofReal_mul,← Complex.ofReal_sum,a,Complex.ofReal_zero]
  have t := congrArg Complex.im (LinearMap.mem_ker.mp (z h.mem))
  rw [ll] at t
  simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,Complex.zero_im] at t
  exact eq_zero_of_mul_self_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_self_nonneg (entry f k X').im)).mp t j (Finset.mem_univ _))

theorem diagonal (h : RealElement K X') (f : Spectrum K.hor)
    (j : Fin (finrank ℂ (Vec V))) :
    ((entry f j X').re : ℂ) = entry f j X' :=
  Complex.ext rfl (h.entry_im f j).symm

theorem real (h : RealElement K X') (u : RealElement K Y') :
    ((traceForm V X' Y').re : ℂ) = traceForm V X' Y' := by
  obtain ⟨f⟩ := K.diagonal.frame
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im,trace_diag f h.mem]
  simp only [Complex.im_sum,Complex.mul_im,h.entry_im f,u.entry_im f,mul_zero,zero_mul,
    add_zero,Finset.sum_const_zero]

theorem positive (h : RealElement K X') (n : X' ≠ 0) : 0 < (traceForm V X' X').re := by
  obtain ⟨f⟩ := K.diagonal.frame
  rw [trace_diag f h.mem]
  simp only [Complex.re_sum,Complex.mul_re,h.entry_im f,zero_mul,sub_zero]
  have v : ∃ j, (entry f j X').re ≠ 0 := by
    by_contra! p
    exact n (diagonal_ext f h.mem fun j => by rw [← h.diagonal f j,p,Complex.ofReal_zero])
  obtain ⟨j,t⟩ := v
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨j,Finset.mem_univ _,mul_self_pos.mpr t⟩

end RealElement

end TraceRoots

end SymbolComplex

end QINilpotent.PaperII
