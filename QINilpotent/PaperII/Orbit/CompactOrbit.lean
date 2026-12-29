module

public import QINilpotent.PaperII.Orbit.Saturation

/-! The compact orbit is the entire connected orbit. The lowering
chart contains a neighbourhood in it, expressed on representatives. -/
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

theorem neutral_push (hg : ClosedGroup G) (y : Y ∈ rootSpace G T 0) :
    push (exp Y) (hSpace T μ) = hSpace T μ :=
  push_eq (hg.exp_mem y.1) (preserves_exp (preserves_neutral y))

theorem Highest.positive_push (h : Highest G D μ) (hg : ClosedGroup G) (y : Y ∈ raising G D) :
    push (exp Y) (hSpace T μ) = hSpace T μ :=
  push_eq (hg.exp_mem (raising_le _ _ y)) (fun _ x => by rw [h.exp_fixed y x]; exact x)

theorem compact_orbit (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) (r : Regular G D)
    (u : Highest G D μ) (a : A ∈ principal G) :
    ∃ B ∈ principal (K G), push A (hSpace T μ) = push B (hSpace T μ) := by
  let S := preserving (hSpace T μ)
  obtain ⟨B,b,m⟩ := compact_lift t hg p r S.isClosed_of_finiteDimensional
    (fun _ _ _ _ => preserves_mul)
    (fun _ y => preserves_exp (preserves_neutral y))
    (fun _ z _ x => by rw [u.exp_fixed z x]; exact x) a
  have k := principal_sub _ b
  have e := push_eq (operators_mul (mem_K.mp (adj_K k)).1 (principal_sub _ a)) m
  refine ⟨B,b,?_⟩
  have f := congrArg (push B) e
  rwa [← push_mul,← mul_assoc,K_mul_adj k,one_mul] at f

noncomputable def orbit (G : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V) : Set (Submodule ℝ V) :=
  (fun A => push A E) '' principal G

theorem orbit_eq (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) (r : Regular G D)
    (u : Highest G D μ) : orbit G (hSpace T μ) = orbit (K G) (hSpace T μ) := by
  refine Subset.antisymm ?_ (image_mono (principal_mono (K_le G)))
  rintro _ ⟨A,a,rfl⟩
  obtain ⟨B,b,e⟩ := compact_orbit t hg p r u a
  exact ⟨B,b,e.symm⟩

theorem lower_near (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D)
    (u : Highest G D μ) :
    ∀ᶠ A in 𝓝 1, A ∈ operators G → ∃ X ∈ lowering G D,
      push A (hSpace T μ) = push (exp X) (hSpace T μ) := by
  filter_upwards [local_triangular t hg r] with A h
  intro a
  obtain ⟨X,x,Y,y,Z,z,rfl⟩ := h a
  exact ⟨_,x,by rw [push_mul,u.positive_push hg z,push_mul,neutral_push hg y]⟩

end QINilpotent.PaperII.Orbit
