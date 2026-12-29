module

public import QINilpotent.PaperII.Orbit.Limit

/-! A transverse plane has lifts along the D-flow whose limit fixes the
highest space. Work with operators throughout, avoiding a choice of
coordinates on the Grassmannian. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

open NormedSpace

def Transverse (E F : Submodule ℝ V) : Prop :=
  Function.Bijective (fun x : F => E.orthogonalProjectionOnto x.val)

theorem lower_transverse (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (u : Highest G D μ) (a : X ∈ lowering G D) :
    Transverse (hSpace T μ) (push (exp X) (hSpace T μ)) := by
  constructor
  · rintro ⟨_,v,hv,rfl⟩ ⟨_,w,hw,rfl⟩ e
    have d := lower_projection t hg p u a
    have f : (⟨v,hv⟩ : hSpace T μ) = ⟨w,hw⟩ := (d ⟨v,hv⟩).symm.trans (e.trans (d ⟨w,hw⟩))
    exact Subtype.ext (congrArg (fun y : V => exp X y) (congrArg Subtype.val f))
  · intro x
    exact ⟨⟨_,x.val,x.property,rfl⟩,lower_projection t hg p u a x⟩

theorem limit_stabilises (h : Transverse (hSpace T μ) F) (e : F ≤ converging D μ)
    {f : Filter ℝ} [f.NeBot] (l : f ≤ atTop) {k : ℝ → V →L[ℝ] V}
    (m : ∀ s, k s ∈ principal (K G))
    (q : ∀ s, push (flow D.val s) F = push (k s) (hSpace T μ))
    (b : B ∈ principal (K G)) (c : Tendsto k f (𝓝 B)) :
    push (B†) (hSpace T μ) = hSpace T μ := by
  apply push_eq (adj_K (principal_sub _ b))
  intro x hx
  obtain ⟨v,hv⟩ := h.surjective (⟨x,hx⟩ : hSpace T μ)
  let z (s : ℝ) := (Real.exp (s * μ D))⁻¹ • flow D.val s v.val
  have y : Tendsto z atTop (𝓝 x) := by
    have d : Tendsto z atTop (𝓝 ((hSpace T μ).orthogonalProjectionOnto v.val).val) :=
      e v.property
    change (hSpace T μ).orthogonalProjectionOnto v.val = _ at hv
    rwa [hv] at d
  have w : Continuous (fun p : (V →L[ℝ] V) × V => (p.1†) p.2) :=
    continuous_fst.star.clm_apply continuous_snd
  apply (hSpace T μ).isClosed_of_finiteDimensional.mem_of_tendsto
    ((w.tendsto (B,x)).comp (c.prodMk_nhds (y.mono_left l)))
  apply Eventually.of_forall
  intro s
  change ((k s)†) (z s) ∈ _
  have g : z s ∈ push (flow D.val s) F :=
    Submodule.smul_mem _ _ ⟨v.val,v.property,rfl⟩
  rw [q] at g
  obtain ⟨v,w,hv⟩ := g
  rw [← hv]
  change ((k s)† * k s) v ∈ _
  rw [(mem_K.mp (principal_sub _ (m s))).2]
  exact w

end QINilpotent.PaperII.Orbit
