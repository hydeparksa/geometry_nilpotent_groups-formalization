module

public import QINilpotent.PaperII.SymbolComplexOrder.Root

/-! Weight labels on the negative-root words spanning the horizontal representation. -/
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
namespace ChamberC
variable {β γ : ι → ℝ}

inductive Tagged (K : ChamberC H ι) (μ : ι → ℝ) (x : Vec V) : (ι → ℝ) → Vec V → Prop
  | start : Tagged K μ x μ x
  | step {θ y δ Z} : Tagged K μ x θ y → δ ∈ K.positiveRoots → K.At (-δ) Z →
      Tagged K μ x (θ-δ) (dv H Z y)

theorem Tagged.eig (h : Tagged K μ u' θ v') (a : Eig K.hor μ u') : Eig K.hor θ v' := by
  induction h with
  | start => exact a
  | step _ _ m i => exact m.shift i

theorem Tagged.loss (h : Tagged K μ u' θ v') : μ-θ ∈ K.cone := by
  induction h with
  | start => rw [sub_self]; exact zero_mem _
  | @step θ y δ Z _ p _ i =>
    rw [show μ-(θ-δ) = μ-θ+δ by abel]
    exact K.cone.add_mem i (AddSubmonoid.subset_closure p)

noncomputable def words (K : ChamberC H ι) (μ : ι → ℝ) (x : Vec V) :=
  Submodule.span ℂ {z | ∃ ν, Tagged K μ x ν z}

theorem lower_words (p : β ∈ K.positiveRoots) (m : K.At (-β) X')
    (h : v' ∈ K.words μ u') : dv H X' v' ∈ K.words μ u' := by
  suffices K.words μ u' ≤ (K.words μ u').comap (dv H X') from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨_,w⟩
  exact Submodule.subset_span ⟨_,Tagged.step w p m⟩

theorem words_start (t : K.Maximal μ) (u : Eig K.hor μ u')
    (p : X' ∈ semisimpleC (fullGroup H.horizontal)) : dv H X' u' ∈ K.words μ u' := by
  let S := (K.words μ u').comap ((dv H).flip u')
  suffices semisimpleC (fullGroup H.horizontal) ≤ S from this p
  apply K.root_span
  intro X x σ e
  have b : u' ∈ K.words μ u' := Submodule.subset_span ⟨_,Tagged.start⟩
  have h : K.At σ X := ⟨x,e⟩
  change dv H X u' ∈ K.words μ u'
  by_cases z : X = 0
  · rw [z,map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  rcases lt_trichotomy (σ K.dir) 0 with l|l|l
  · exact lower_words (h.root l z) (by rwa [neg_neg]) b
  · suffices Submodule.span ℂ (range K.axis) ≤ S from this (h.neutral l)
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    change K.hor y u' ∈ K.words μ u'
    rw [u y]
    exact Submodule.smul_mem _ _ b
  have n : dv H X u' = 0 := by
    by_contra v
    exact (t _ ⟨_,v,h.shift u⟩).not_gt (lt_add_of_pos_right _ l)
  rw [n]
  exact Submodule.zero_mem _

theorem words_span (a : Absolute H) (t : K.Maximal μ) (u : Eig K.hor μ u') (n : u' ≠ 0) :
    K.words μ u' = ⊤ := by
  have h {ν z} (b : Tagged K μ u' ν z) : ∀ X ∈ semisimpleC (fullGroup H.horizontal),
      dv H X z ∈ K.words μ u' := by
    induction b with
    | start => exact fun _ s => words_start t u s
    | @step θ y δ Z _ s m d =>
      intro X x
      rw [show dv H X (dv H Z y) = _ from (diffV _).leibnizC
        (mem_algebra (closed_full H) x) (mem_algebra (closed_full H) m.1) y]
      exact Submodule.add_mem _ (lower_words s m (d _ x)) (d _ (semi_br (closed_full H) x m.1))
  have b : K.words μ u' ≠ ⊥ := fun h =>
    n ((Submodule.mem_bot ℂ).mp (h ▸ (show u' ∈ K.words μ u' from Submodule.subset_span
      ⟨_,Tagged.start⟩)))
  refine (a _ ?_).resolve_left b
  intro X x v z
  suffices K.words μ u' ≤ (K.words μ u').comap (dv H X) from this z
  apply Submodule.span_le.mpr
  rintro v ⟨_,m⟩
  exact h m _ x

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
