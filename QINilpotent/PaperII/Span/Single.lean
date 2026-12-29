module

public import QINilpotent.PaperII.Span.Wall

/-! The first wall at which a common active root vanishes
exposes at least two independent vectors, both in the original
summand. No choice of a generic point on a facet is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

theorem Family.in_summand (f : Family G D μ S)
    (h : ∀ ν ∈ S, ν ≠ μ → x ∈ (cyclic G (hSpace T ν))ᗮ) :
    x ∈ cyclic G (hSpace T μ) := by
  let E := cyclic G (hSpace T μ)
  have d : E ⊔ (Eᗮ ⊓ (ℝ ∙ x)ᗮ) = ⊤ := by
    refine f.spans fun ν m => ?_
    by_cases n : ν = μ
    · rw [n]; exact le_sup_left
    refine le_trans (le_inf (f.orthogonal m f.first n) ?_) le_sup_right
    intro y hy
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((real_inner_comm _ _).trans (h ν m n y hy))
  have p : x ∈ E ⊔ (Eᗮ ⊓ (ℝ ∙ x)ᗮ) := d ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ V))
  obtain ⟨y,hy,z,hz,t⟩ := Submodule.mem_sup.mp p
  have a : ⟪x,z⟫ = 0 := hz.2 x (Submodule.mem_span_singleton_self x)
  rw [← t,inner_add_left,hz.1 y hy,zero_add,inner_self_eq_zero] at a
  rw [a,add_zero] at t
  exact t ▸ hy

theorem Family.pure (f : Family G D μ S) (k : Dominant G D H)
    (l : ∀ ν ∈ S, ν ≠ μ → ν H < μ H) :
    ∃ R, Exposes H (μ H) R ∧ faceSpace R ≤ cyclic G (hSpace T μ) := by
  have m : hWeights T ⊆ {α : T →ₗ[ℝ] ℝ | α H ≤ μ H} := by
    refine f.covers fun ν a => (f.upper (f.highest a) k).trans (face_mono ?_)
    intro β b
    change β H ≤ μ H
    rcases eq_or_ne ν μ with rfl|n
    · exact b
    exact le_trans b (l ν a n).le
  refine ⟨{α ∈ hWeights T | α H = μ H},⟨fun _ h => h.1,fun _ h => m h,
    fun _ h => ⟨fun a => a.2,fun e => ⟨h,e⟩⟩⟩,face_le ?_⟩
  intro α a x hx
  refine f.in_summand fun ν w n => ?_
  have notin : α ∉ {γ : T →ₗ[ℝ] ℝ | γ H ≤ ν H} := by
    simp only [mem_ofPred_eq,a.2,not_le,l ν w n]
  exact Submodule.orthogonal_le (f.upper (f.highest w) k) (off_face f.torus.toCommuting notin hx)

theorem Family.single (f : Family G D μ S)
    (same : ∀ ν ∈ S, active G D ν = active G D μ) :
    ∃ (H : T) (R : Set (T →ₗ[ℝ] ℝ)), Exposes H (μ H) R ∧ faceSpace R ≤ cyclic G (hSpace T μ) ∧
      2 ≤ finrank ℝ (faceSpace R) := by
  obtain ⟨H,α,k,a,z,l⟩ := f.wall same
  obtain ⟨R,g,b⟩ := f.pure k l
  obtain ⟨X,h,n⟩ := mem_adjointWeights.mp a.1.2
  obtain ⟨x,m,w⟩ := mem_weights.mp f.top.occurs
  have u := f.top.highest G
  have v := f.independent u a h n m w
  refine ⟨H,R,g,b,two_le ?_ ?_ v⟩
  · have d : μ + -α ∈ hWeights T := mem_weights.mpr ⟨_,root_shift h m,f.move u a h n m w⟩
    refine in_face ((g.on_face _ d).mpr ?_) (root_shift h m)
    rw [LinearMap.add_apply,LinearMap.neg_apply,z,neg_zero,add_zero]
  exact in_face ((g.on_face μ f.top.occurs).mpr rfl) m

end QINilpotent.PaperII.Span
