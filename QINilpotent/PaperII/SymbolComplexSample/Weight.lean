module

public import QINilpotent.PaperII.SymbolComplexSample.Invariance
public import QINilpotent.PaperII.SymbolComplexWeights.Select

/-! Cartan projections preserve the homogeneous characteristic constraints. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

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
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {w : Dual ℂ (Vec (Chain L n))} {U : Chain L n →ₗ[ℝ] Bundle H}
    (f : Spectrum K.hor) (g : Spectrum (K.ch n))

noncomputable abbrev Ix (V : Type*) [AddCommMonoid V] [Module ℝ V] :=
  Fin (finrank ℂ (Vec V))

noncomputable def cost {r : ℕ} (p : Words (Ix V) (Ix (Chain L n)) r) :=
  (p.1.val.map f.wt).sum + g.wt p.2

theorem delta_axis (l : List (Ix V)) (j : Ix (Chain L n)) (t : ι) :
    delta f.basis g.basis H ξ w j l (K.axis t) =
      (((l.map f.wt).sum + g.wt j) t : ℂ) * ((l.map (ξ ∘ f.basis)).prod * w (g.basis j)) := by
  induction l with
  | nil =>
    rw [List.map_nil,List.sum_nil,zero_add,List.map_nil,List.prod_nil,one_mul]
    change w (K.ch n t (g.basis j)) = _
    rw [g.eig j t,map_smul,smul_eq_mul]
  | cons a l ih =>
    rw [delta_cons,ih,List.map_cons,List.sum_cons,List.map_cons,List.prod_cons,Function.comp_apply]
    have z : dv H (K.axis t) (f.basis a) = (f.wt a t : ℂ) • f.basis a := f.eig a t
    rw [z,map_smul,smul_eq_mul]
    simp only [Pi.add_apply,Complex.ofReal_add]
    ring

theorem table_axis (c : Covariant H U) (t : ι) (r : ℕ)
    (a : Words (Ix V) (Ix (Chain L n)) r → ℂ)
    (h : a ∈ table f.basis g.basis ((act H).comp i) U r) :
    (fun p => (cost f g p t : ℂ) * a p) ∈ table f.basis g.basis ((act H).comp i) U r := by
  induction h using Submodule.span_induction with
  | mem b m =>
    obtain ⟨ξ,w,d,rfl⟩ := m
    have e : (fun p => (cost f g p t : ℂ) * sample f.basis g.basis r ξ w p)
        = increments f.basis g.basis H r ξ w (K.axis t) :=
      funext fun p => (delta_axis f g p.1.val p.2 t).symm
    rw [e]
    exact increments_mem _ _ c d (K.in_alg t) _
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact Submodule.zero_mem _
  | add b u _ _ h k =>
    simp only [Pi.add_apply,mul_add]
    exact Submodule.add_mem _ h k
  | smul b u _ h =>
    simp only [Pi.smul_apply,mul_smul_comm]
    exact Submodule.smul_mem _ b h

theorem table_project (c : Covariant H U) (t : CharH H U ξ w) (r : ℕ) (θ : ι → ℝ) :
    ∃ b ∈ table f.basis g.basis ((act H).comp i) U r,
      (∀ j, cost f g j = θ → b j = sample f.basis g.basis r ξ w j) ∧
      ∀ j, cost f g j ≠ θ → b j = 0 := by
  classical
  let T := table f.basis g.basis ((act H).comp i) U r
  let _ := Fintype.ofFinite (Words (Ix V) (Ix (Chain L n)) r)
  have z (u : ι) (b : ℂ) (_ : (θ u : ℂ) - b ≠ 0) (a) (h : a ∈ T) :
      (fun j => ((θ u : ℂ)-b)⁻¹ * ((cost f g j u : ℂ)-b) * a j) ∈ T := by
    simp only [mul_assoc,sub_mul]
    exact T.smul_mem _ (T.sub_mem (table_axis f g c u r a h) (T.smul_mem _ h))
  obtain ⟨b,v,m,p⟩ := isolate (cost f g (r := r)) (· ∈ T) θ z
    (Finset.univ.image (cost f g (r := r))) (sample_mem f.basis g.basis t r)
  exact ⟨b,v,m,fun j => p j (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

end SymbolComplex

end QINilpotent.PaperII
