module

public import QINilpotent.PaperII.Coercivity.Norm

/-! Each orbit line gives one test. Their common kernel on all
endomorphisms lies in the kernel of the infinitesimal commutators
on the orbit span. -/
@[expose] public section
namespace QINilpotent.PaperII.Coercivity
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology Detection Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {m : ℝ} {f g : (V ≃ₗ[ℝ] V) → ℝ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep (fullGroup H.horizontal) W} {v w : W} {ℓ : Dual ℝ W}
    {X Y : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)}
    (s : NormalBetween (fullGroup H.horizontal) M) (h : Witness ρ M v ℓ) (t : Tested H ρ)
    (m : ℝ)

include s h t

theorem off_control (u : w ∈ compactOrbit ρ (fullGroup H.horizontal) v) :
    Controlled H M m (fun a => ‖off w (ρ.act (operator a))‖^2) := by
  obtain ⟨C,c,d⟩ := bounded ρ m
  obtain ⟨f,e⟩ := norm_coefficient h s w u
  obtain ⟨P,p,k⟩ := t w f
  have z := e _ (one_mem M)
  rw [ρ.one] at z
  change f w = ‖w‖ - ⟪w,w⟫ at z
  rw [real_inner_self_eq_norm_sq,h.norm u,one_pow,sub_self] at z
  refine ⟨_,p.smul (2*C),by rw [Pi.smul_apply,k.one,z,smul_zero],?_⟩
  intro a ma b A r
  rw [Pi.smul_apply,k r,e _ (mem_operators.mpr ma),smul_eq_mul]
  exact off_bound w (h.norm u) _ (d _ b.1)

theorem commutator_control (x : X ∈ alg (fullGroup H.horizontal))
    (u : w ∈ compactOrbit ρ (fullGroup H.horizontal) v) :
    Controlled H M m (fun a => ‖br (ρ.act (operator a)) (ρ.d X) w‖^2) := by
  let O := compactOrbit ρ (fullGroup H.horizontal) v
  let C := (ContinuousLinearMap.apply ℝ W w).toLinearMap.comp (br.flip (ρ.d X))
  apply controlled_family (fun a => ρ.act (operator a)) (fun z : O => off z.val) C
  · intro S b
    exact h.commutes (closed_full H) x (fun y d => b ⟨y,d⟩) u
  · intro z
    exact off_control s h t m z.property

theorem difference_control (x : X ∈ alg (fullGroup H.horizontal))
    (u : w ∈ compactOrbit ρ (fullGroup H.horizontal) v) :
    Controlled H M m (fun a => ‖ρ.d (X - operator a⁻¹ * X * operator a) w‖^2) := by
  obtain ⟨C,_,d⟩ := bounded ρ m
  apply ((commutator_control s h t m x u).smul (sq_nonneg C)).mono
  intro a ma b
  have a₁ := mem_operators.mpr (s.upper ma)
  have a₂ := mem_operators.mpr ((fullGroup H.horizontal).inv_mem (s.upper ma))
  have eq : ρ.d (X - operator a⁻¹ * X * operator a) w =
      ρ.act (operator a⁻¹) (br (ρ.act (operator a)) (ρ.d X) w) := by
    rw [map_sub]
    change ρ.d X w - ρ.d (operator a⁻¹ * X * operator a) w =
      ρ.act (operator a⁻¹) (ρ.act (operator a) (ρ.d X w) - ρ.d X (ρ.act (operator a) w))
    rw [map_sub,← ρ.product a₂ a₁,inv_op,ρ.one,
      ρ.d_conj (closed_full H) a₂ a₁ (inv_op a) x]
    rfl
  rw [eq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((ρ.act (operator a⁻¹)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (d _ b.2) (norm_nonneg _))) 2

end QINilpotent.PaperII.Coercivity
