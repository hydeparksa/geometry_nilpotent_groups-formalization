module

public import QINilpotent.PaperII.Higher.Leaf

/-! Every class at an even loss is fixed by the pointwise stabiliser of the face diagram. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem supported (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : ξ ∈ AddSubmonoid.closure J) (h : Words e i c σ q)
    {z : classes H q n j}
    (m : z ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ)) :
    chain q (n+1) z.val ∈ part (leafSpace e i (piece μ J)) (n+1) := by
  obtain ⟨Z,t⟩ := outside f.toChamber a
  exact WallSpectrum.supported (f.exposes t) f.torus f.polar h m
    (by rw [LinearMap.sub_apply,LinearMap.smul_apply,loss_vanish t.vanish l,
      sub_zero,smul_eq_mul])

theorem shifted_level (h : Words e i c σ q) {z : classes H q n j}
    (m : z ∈ weight ((representation f.polar h n j).axis T) ν) (Z : T) (b : ℕ) :
    chain q (n+1) z.val ∈ level (extend H (shift μ b Z)) (n+1)
      ((j:ℝ)*((b:ℝ)-μ Z) + ν Z) := by
  let ρ := representation f.polar h n j
  have a := f.torus.le Z.property
  have g : ρ.act (shift μ b Z) z = Real.exp ((j:ℝ)*((b:ℝ)-μ Z) + ν Z) • z := by
    rw [shift,← one_mul (flow _ _),← smul_mul_assoc,
      ρ.product (scalar_blocks H _ (Real.exp_pos _)) (f.closed.line a _),
      ρ.eigen f.closed a (mem_weight_rep.mp m _),Face.scalar_class f.polar h (Real.exp_pos _),
      smul_smul,← Real.exp_natCast_mul,← Real.exp_add,one_mul]
  rw [eigen,← Face.action_limit f.polar h (subset_closure (f.shifted Z b)),g]
  exact map_smul (chain q (n+1)) _ _

theorem fixed_class (a : J ⊆ nodes (fullGroup H.horizontal) Y) (l : EvenLoss J ξ)
    (p : Even j) (h : Words e i c σ q) {z : classes H q n j}
    (m : z ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ))
    (r : X ∈ operators (Mstar (fullGroup H.horizontal) Y))
    (g : ∀ α ∈ J, (mem_Mstar.mp r).1.twist α = α) :
    (representation f.polar h n j).act X z = z := by
  obtain ⟨b,Z,s⟩ := f.signs a r g
  obtain ⟨k,v,e⟩ := s.even l p
  have u := f.shifted_level h m Z b
  rw [e] at u
  have y := f.supported a (ξ := ξ) (by obtain ⟨_,g₀,rfl⟩ := l; exact add_mem g₀ g₀) h m
  have w := signed_push (f.signed_face a s) y u v
  apply evaluate_injective H q n j
  change Homology.pairing H n j (chain q _ ((representation f.polar h n j).act X z).val) = Homology.pairing H n j (chain q _ z.val)
  rw [Face.action_limit f.polar h (subset_closure (mem_K.mp s.compact).1),w]

end Frame

end QINilpotent.PaperII.Higher
