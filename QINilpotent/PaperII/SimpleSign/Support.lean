module

public import QINilpotent.PaperII.SimpleSign.SimpleCycle

/-! An operator fixing a full loss maps its support into itself. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering WallSpectrum
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}

theorem twist_support (c : Chamber M D) (j : J ⊆ nodes M D)
    (u : Wall.Full J ξ) (b : X ∈ operators (Mstar M D))
    (p : (mem_Mstar.mp b).1.twist ξ = ξ) (a : α ∈ J) :
    (mem_Mstar.mp b).1.twist α ∈ J := by
  let d := (mem_Mstar.mp b).1
  obtain ⟨Z,h⟩ := outside c j
  obtain ⟨ν,m,rfl⟩ := u.contains _ a
  have t := (h.exact (AddSubmonoid.closure_mono (nodes_image c b j) (losses d m))).1
  by_contra k
  have v := h.unit _ (node c b (j a)) k
  have w : (d.twist α + d.twist ν) Z = 0 := (LinearMap.congr_fun p Z).trans
    (loss_vanish h.vanish u.mem)
  rw [LinearMap.add_apply,v] at w
  linarith

theorem twist_length (b : X ∈ operators (Mstar M D)) (α : T →ₗ[ℝ] ℝ) :
    factor ((mem_Mstar.mp b).1.twist α) = factor α := by
  rw [factor,factor,twist_pair]

theorem TripleEdge.separates (g : TripleEdge M D α β) (c : Chamber M D) : SeparatesNodes M D {α,β} ξ := by
  intro X b _
  have t := g.bond.ratio (ne_of_positive g.short.1) (ne_of_positive g.long.1)
  have f : factor α ≠ factor β := by
    norm_num at t
    linarith [factor_pos (ne_of_positive g.short.1)]
  have l (δ) (m : δ ∈ nodes M D) := node c b m
  rintro δ (rfl|rfl)
  · have u := l _ g.short
    rw [g.whole] at u
    exact (mem_insert_iff.mp u).resolve_right (fun k => f (Frame.same_length b (mem_singleton_iff.mp k)))
  have u := l _ g.long
  rw [g.whole] at u
  exact mem_singleton_iff.mp ((mem_insert_iff.mp u).resolve_left (fun k => f (Frame.same_length b k).symm))

end QINilpotent.PaperII.Higher
