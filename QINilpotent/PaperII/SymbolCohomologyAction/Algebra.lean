module

public import QINilpotent.PaperII.SymbolCohomologyFirst.Horizontal

/-! Action on ideal cohomology by infinitesimal graded automorphisms preserving the horizontal line. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}

def Keeps (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (X : Vec (V →L[ℝ] V)) (r : ℂ) :=
  X ∈ algebraC (fullGroup H.horizontal) ∧ ∀ u, ρ (dv H X u) = r * ρ u

theorem keeps_axis (w : RowEig K.hor μ ρ) (j : ι) : Keeps H ρ (K.axis j) (μ j) :=
  ⟨K.in_alg j,w j⟩

theorem keeps_raising (h : K.Highest μ ρ) (m : K.Negative X) : Keeps H ρ X 0 :=
  ⟨mem_algebra (closed_full H) m.1,fun v => by rw [h.top _ m,zero_mul]⟩

theorem keeps_all (m : X ∈ algebraC (fullGroup H.horizontal)) : Keeps H 0 X 0 :=
  ⟨m,fun _ => by rw [LinearMap.zero_apply,zero_mul]⟩

namespace Keeps

variable (a : Keeps H ρ X r)

include a in
theorem cap (B : Vec (Chain L (n+1))) :
    capMap H ρ n (dc H (n+1) X B) = r • capMap H ρ n B + dc H n X (capMap H ρ n B) := by
  have t : (cov H ρ).comp (dl H X) = r • cov H ρ := by
    apply LinearMap.ext
    intro x
    change ρ (base H.first (dl H X x)) = _
    rw [action_first H a.1]
    exact a.2 _
  rw [capMap,action_con H a.1,t,map_smul,LinearMap.smul_apply]

include a in
theorem preserves (d : B ∈ domain H ρ n q) : dc H (n+1) X B ∈ domain H ρ n q := by
  rw [in_domain,degree_cut H,a.cap,action_cut H a.1,(degree_cut H).mp d.1,
    (in_domain.mp d).2,smul_zero,map_zero,zero_add]
  exact ⟨rfl,rfl⟩

include a in
theorem cycles (d : B ∈ cyclesC H ρ n q) : dc H (n+1) X B ∈ cyclesC H ρ n q :=
  ⟨a.preserves d.1,by
    apply LinearMap.mem_ker.mpr
    rw [action_bd H a.1,(in_cycles.mp d).2,map_zero]⟩

include a in
theorem boundaries (d : B ∈ boundariesC H ρ n q) : dc H (n+1) X B ∈ boundariesC H ρ n q := by
  obtain ⟨C,m,rfl⟩ := d
  exact ⟨_,a.preserves m,action_bd H a.1 C⟩

noncomputable def action (a : Keeps H ρ X r) (n q : ℕ) : Pull H ρ n q ρ n q :=
  ⟨dc H (n+1) X,fun _ => a.cycles,fun _ => a.boundaries⟩

noncomputable abbrev act (a : Keeps H ρ X r) (n q : ℕ) : End ℂ (Classes H ρ n q) :=
  (a.action n q).cohom

end Keeps

noncomputable abbrev act (m : X ∈ algebraC (fullGroup H.horizontal)) (n q : ℕ) :=
  (keeps_all m).act n q

theorem act_realise (R : Cohomology H n q M) (P : Gauge H n)
    (m : X ∈ algebraC (fullGroup H.horizontal)) (l : Dual ℂ (Vec M)) :
    act m n q (realise R P l) = realise R P (l.comp (dm R X)) := by
  rw [realise_apply,act,Keeps.act,Pull.on_class,realise_apply,equal_iff]
  intro B _
  change l (base (R.project P) (dc H _ X B)) = l (dm R X (base (R.project P) B))
  rw [action_project H m]

end SymbolComplex.Cohom

end QINilpotent.PaperII
