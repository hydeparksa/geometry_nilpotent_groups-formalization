module

public import QINilpotent.PaperII.SymbolTestField.Observation

/-! Algebraic extension of the weak limit on smooth families. All identities
are imposed before extending the limit. No convergence or boundedness of
higher-weight components is used. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    {θ : G → Form L n} {σ : fullGroup H.horizontal}

structure Approx (H : Stratified e D i c) (n : ℕ) where
  form : fullGroup H.horizontal → ℝ → G → Form L n
  sm : ∀ a t, smooth e (form a t)

structure Limit where
  L : Dual ℂ (ℝ → ℂ)
  eval : ∀ (f : ℝ → ℂ) a, Tendsto f (𝓝[>] 0) (𝓝 a) → L f = a

theorem limit_exists : Nonempty Limit := by
  obtain ⟨L,h⟩ := limit_extension (𝓝[>] (0:ℝ))
  exact ⟨L,h⟩

namespace Approx

variable (b : Limit) (u : Approx H n)

noncomputable def der : Approx H (n+1) where
  form a t := exterior e (u.form a t)
  sm a t := smooth_exterior H (u.sm a t)

noncomputable def values (a : fullGroup H.horizontal) (t : ℝ) :=
  (observe vol (u.sm a t)).comp (pushChain (lift a) n)

noncomputable def read : Chain L n →ₗ[ℝ] Bundle H where
  toFun C a := (b.L.restrictScalars ℝ).comp
    (LinearMap.pi (fun t => u.values vol a t C))
  map_add' := by
    intro x y
    funext a
    apply LinearMap.ext
    intro φ
    change b.L (fun t => u.values vol a t (x+y) φ) = b.L _ + b.L _
    rw [← map_add]
    congr 1
    funext t
    rw [map_add]
    rfl
  map_smul' := by
    intro r x
    funext a
    apply LinearMap.ext
    intro φ
    change b.L (fun t => u.values vol a t (r • x) φ) = r • b.L _
    rw [← LinearMap.map_smul_of_tower]
    congr 1
    funext t
    rw [map_smul]
    rfl

theorem read_apply (C : Chain L n) (a : fullGroup H.horizontal) (φ : Kernel e) :
    u.read vol b C a φ = b.L (fun t => u.values vol a t C φ) := rfl

theorem read_der (f : Frame H Y μ) (B : Chain L (n+1)) :
    u.der.read vol b B = u.read vol b (boundaryMap H _ B) + lower f (act H) (u.read vol b) B := by
  funext a
  apply LinearMap.ext
  intro φ
  rw [Pi.add_apply,LinearMap.add_apply,read_apply,read_apply]
  have z (t : ℝ) : u.der.values vol a t B φ =
      u.values vol a t (boundaryMap H _ B) φ +
        ∑ k, -(u.values vol a t (cap (f.dual k) _ B)
          (testField (stratifiedLaw H) univ (lift a (f.basis k)) φ)) := by
    have eq := LinearMap.congr_fun (observe_formula vol f a (u.sm a t) B) φ
    rw [LinearMap.add_apply,LinearMap.sum_apply] at eq
    exact eq
  let v (k : Fin (finrank ℝ L)) (t : ℝ) := -(u.values vol a t (cap (f.dual k) _ B)
    (testField (stratifiedLaw H) univ (lift a (f.basis k)) φ))
  have p : (fun t => u.der.values vol a t B φ) =
      (fun t => u.values vol a t (boundaryMap H _ B) φ) + ∑ k, v k := by
    funext t
    rw [Pi.add_apply,Finset.sum_apply]
    exact z t
  rw [p,map_add,_root_.map_sum,lower,Finset.sum_apply,LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [act_apply,weakField_apply,read_apply,← map_neg]
  rfl

end Approx

end SymbolTest

end QINilpotent.PaperII
