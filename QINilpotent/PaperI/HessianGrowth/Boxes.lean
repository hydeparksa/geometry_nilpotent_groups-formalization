module

public import QINilpotent.PaperI.HessianUnit.Theorem

/-! The box convention of §3 on vector-valued fields. Test each fixed scalar row and reuse the power estimates of §7. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {σ : DyadicLaw G} {a b d : ℝ} {f g : G → Ω → U}
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {z : G → Ω → V}

def Boxes (μ : Measure Ω) (σ : DyadicLaw G) (a : ℝ) (f : G → Ω → U) : Prop :=
  ∀ C : Set G, IsCompact C →
    Growth μ (fun i : ℕ × C => (2:ℝ)^i.1) a (fun i => f (σ.act i.1 i.2))

namespace Boxes

theorem raise (h : Boxes μ σ a f) (le : a ≤ b) : Boxes μ σ b f :=
  fun _ hc => (h _ hc).raise le

theorem congr (h : Boxes μ σ a f) (he : ∀ x, f x =ᵐ[μ] g x) : Boxes μ σ a g :=
  fun _ hc => (h _ hc).congr fun _ => he _

theorem map (h : Boxes μ σ a f) (P : U →ₗ[ℝ] V) :
    Boxes μ σ a (fun x ω => P (f x ω)) :=
  fun _ hc => (h _ hc).linear P

theorem add (h : Boxes μ σ a f) (k : Boxes μ σ a g) :
    Boxes μ σ a (fun x ω => f x ω + g x ω) :=
  fun _ hc => (h _ hc).add (k _ hc)

theorem sub (h : Boxes μ σ a f) (k : Boxes μ σ a g) :
    Boxes μ σ a (fun x ω => f x ω - g x ω) :=
  fun _ hc => (h _ hc).sub (k _ hc)

theorem scale (h : Boxes μ σ a f) (r : ℝ) : Boxes μ σ a (fun x ω => r • f x ω) :=
  fun _ hc => (h _ hc).scale r

theorem neg (h : Boxes μ σ a f) : Boxes μ σ a (fun x ω => -f x ω) := h.map (-LinearMap.id)

theorem div {u : G → Ω → ℝ} (h : Boxes μ σ a u) (r : ℝ) :
    Boxes μ σ a (fun x ω => u x ω / r) := by
  simpa only [smul_eq_mul,div_eq_inv_mul] using h.scale r⁻¹

theorem bilinear [FiniteDimensional ℝ U] (h : Boxes μ σ a f) (k : Boxes μ σ b z)
    (P : U →ₗ[ℝ] V →ₗ[ℝ] W) : Boxes μ σ (a+b) (fun x ω => P (f x ω) (z x ω)) :=
  fun _ hc => (h _ hc).bilinear (k _ hc) P

theorem triple [FiniteDimensional ℝ U] {w : G → Ω → U}
    (h : Boxes μ σ a f) (k : Boxes μ σ b g) (j : Boxes μ σ d w) (T : Triple U ℝ) :
    Boxes μ σ (a+b+d) (fun x ω => T.T (f x ω) (g x ω) (w x ω)) :=
  (h.bilinear k T.T).bilinear j (LinearMap.id : Dual ℝ U →ₗ[ℝ] Dual ℝ U)

end Boxes

end QINilpotent.PaperI.Powers
