module

public import QINilpotent.PaperII.Quarter.Turn

/-! The compressed neutral action is skew and hence commutes
with the quarter turn. The extension theorem preserves both the
square and the adjoint. -/
@[expose] public section
namespace QINilpotent.PaperII.Quarter
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct
open EntirePlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J K : V →L[ℝ] V}
variable {Q : E →L[ℝ] E} {N : cyclic G E →L[ℝ] cyclic G E}

structure ComplexStructure (G : Subgroup (V ≃ₗ[ℝ] V)) (J : V →L[ℝ] V) : Prop where
  skew : J† = -J
  square : ∀ x, J (J x) = -x
  central : ∀ A ∈ principal G, Commute J A

theorem Turn.central (q : Turn Q) (h : ClosedGroup G) (T : Submodule ℝ (V →L[ℝ] V)) :
    Centralises G T Q := by
  intro X a
  have t := (h.skew_iff.mp a.2).2
  obtain ⟨r,w⟩ := q.axis (compress E E X) (by rw [compress_adj,t,map_neg])
  rw [w]
  show Q * (r • Q) = (r • Q) * Q
  apply ContinuousLinearMap.ext
  intro v
  change Q (r • Q v) = r • Q (Q v)
  rw [map_smul]

theorem Turn.adjoint (q : Turn Q) (h : BlockCentral G Q) (p : PolarGroup G)
    (u : Extends Q N) : N† = -N := by
  apply (u.adjoint h p).unique
  rw [q.skew]
  intro A a v
  apply Subtype.ext
  change -(N (generator a v)).val = A (-(Q v).val)
  rw [u,map_neg]
  rfl

theorem Turn.product (q : Turn Q) (u : Extends Q N) : ∀ z, N (N z) = -z := by
  have w : N * N = -1 := by
    apply (u.mul u).unique
    intro A a v
    apply Subtype.ext
    change -(A v.val) = A (Q (Q v)).val
    rw [q.square,Submodule.coe_neg,map_neg]
  exact fun z => DFunLike.congr_fun w z

theorem ambient {M : E →L[ℝ] E} (s : E = ⊤)
    (w : M† = -M) (t : ∀ v, M (M v) = -v) (a : BlockCentral G M) :
    ∃ J : V →L[ℝ] V, ComplexStructure G J ∧ ∀ x : E, J x.val = (M x).val := by
  let J := E.subtypeL.comp (M.comp E.orthogonalProjectionOnto)
  have f (x : E) : J x.val = (M x).val := by
    change (M (E.orthogonalProjectionOnto x.val)).val = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have z (x : V) : x ∈ E := s.symm ▸ Submodule.mem_top
  refine ⟨J,⟨?_,?_,?_⟩,f⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have r := ContinuousLinearMap.adjoint_inner_left M (⟨y,z y⟩ : E) (⟨x,z x⟩ : E)
    rw [w] at r
    change ⟪x,J y⟫ = ⟪-(J x),y⟫
    rw [f ⟨x,z x⟩,f ⟨y,z y⟩]
    exact r.symm
  · intro x
    rw [f ⟨x,z x⟩,f,t]
    rfl
  intro A h
  have b : A ∈ preserving E := fun _ _ => z _
  show J * A = A * J
  apply ContinuousLinearMap.ext
  intro x
  let v : E := ⟨x,z x⟩
  change J (A v.val) = A (J v.val)
  rw [← compress_value b v,f,f,← compress_value b (M v)]
  exact congrArg Subtype.val (DFunLike.congr_fun (a h).eq v)

theorem extend (p : Generated G D μ) {Q : hSpace T μ →L[ℝ] hSpace T μ} (q : Turn Q) :
    ∃ J : V →L[ℝ] V, ComplexStructure G J ∧
      ∀ x : hSpace T μ, J x.val = (Q x).val := by
  have b : BlockCentral G Q :=
    fun _ a => (q.central p.closed T).compression p.torus p.closed p.polar p.regular p.highest a
  obtain ⟨M,m⟩ := b.extend p.polar
  obtain ⟨J,j,f⟩ := ambient p.spans (q.adjoint b p.polar m) (q.product m) m.commutes
  refine ⟨J,j,fun x => ?_⟩
  have z := f (generator (principal_one _) x)
  rw [m] at z
  exact z

end QINilpotent.PaperII.Quarter
