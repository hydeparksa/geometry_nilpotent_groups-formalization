module

public import QINilpotent.PaperII.SymbolLossWeight.Dominance
public import QINilpotent.PaperII.FaceOrbit.Twist

/-! A chamber representative transports the loss cone and the hypothesis excluding higher relations. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}

variable (g : Generated (fullGroup H.horizontal) Y μ)
    (a : U ∈ operators (Mstar (fullGroup H.horizontal) Y))

include g a

theorem twist_label (q : ℕ) (δ : T →ₗ[ℝ] ℝ) :
    (mem_Mstar.mp a).1.twist (label q μ δ) =
      label q μ ((mem_Mstar.mp a).1.twist δ) := by
  let h := (mem_Mstar.mp a).1
  have t : h.twist μ = μ := FaceOrbit.fixes g a
  change h.twist _ = label _ _ (h.twist _)
  rw [← t]
  have z : h.twist (label q (h.twist μ) δ) = h.twist (label q μ δ) := by rw [t]
  rw [z]
  rfl

theorem rotate_weight (t : r ∈ weight (R.ρ.axis T) (label q μ δ)) :
    R.ρ.act U r ∈ weight (R.ρ.axis T) (label q μ ((mem_Mstar.mp a).1.twist δ)) := by
  rw [← twist_label g a]
  exact Rep.twist g.torus g.closed (mem_Mstar.mp a).1 t

theorem rotate_killed (h : Killed R Y r) : Killed R Y (R.ρ.act U r) := by
  obtain ⟨n,k⟩ := mem_Mstar.mp a
  intro X x
  have e := k.adjoint n.orthogonal x
  have f := R.ρ.d_rotate g.closed n.orthogonal (raising_le _ _ e) r
  rwa [cancel_rot n.orthogonal,h _ e,map_zero] at f

theorem rotate_cone (t : δ ∈ cone H Y) : (mem_Mstar.mp a).1.twist δ ∈ cone H Y :=
  AddSubmonoid.closure_mono (FaceOrbit.nodes_image g.toChamber a (J := nodes _ _) le_rfl)
    (FaceOrbit.losses (mem_Mstar.mp a).1 t)

theorem rotate_node (t : (mem_Mstar.mp a).1.twist δ ∈ nodes (fullGroup H.horizontal) Y) :
    δ ∈ nodes (fullGroup H.horizontal) Y := by
  have e := FaceOrbit.node g.toChamber (adj_Mstar a) t
  change (mem_Mstar.mp a).1.adjoint.twist ((mem_Mstar.mp a).1.twist δ) ∈ _ at e
  rwa [Normalises.cancel_twist] at e

theorem rotate_higher (t : NoHigher H Y μ 1 q δ) :
    NoHigher H Y μ 1 q ((mem_Mstar.mp a).1.twist δ) := by
  intro j u κ c B p m
  by_contra v
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology g.polar 1 j
  have b := class_weight (R := R) g p m
  have n := mt (R.kernel ⟨_,m,p.1⟩).mp v
  have z := R.ρ.nonzero (mem_K.mp (mem_Mstar.mp (adj_Mstar a)).1.orthogonal).1 n
  obtain ⟨C,d,l,w⟩ := occurrence g (rotate_weight g (adj_Mstar a) b) z
  apply w
  refine t u ?_ d l
  have e := rotate_cone g (adj_Mstar a) c
  let h := (mem_Mstar.mp a).1
  change h.adjoint.twist (h.twist δ - κ) ∈ cone H Y at e
  have f : h.adjoint.twist (h.twist δ - κ) = δ - h.adjoint.twist κ :=
    (show h.adjoint.twist (h.twist δ - κ) =
      h.adjoint.twist (h.twist δ) - h.adjoint.twist κ from rfl).trans
      (by rw [h.cancel_twist])
  rwa [f] at e

end SymbolLoss

end QINilpotent.PaperII
