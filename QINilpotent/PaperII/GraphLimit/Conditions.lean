module

public import QINilpotent.PaperII.GraphLimit.Family

/-! The simultaneous linear conditions (mult:linear) for every attained
block. Their definition uses the actual two projected coordinates,
so the subspace acts on real linear maps. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLimit
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open GenericFrame OrbitForms WeakMinor FormSpan
open MatrixGroup Variation Adapted Orbit
open MeasureTheory.Measure (IsHaarMeasure)

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G}
    {k l : ℝ≥0} {x y : G} {r : ℝ}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    {J : Subgroup (V ≃ₗ[ℝ] V)} {d : ℕ}
    {α : Form V d}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G}
variable {A : V →ₗ[ℝ] V}
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [SecondCountableTopology G] {ι : Type*} {P : ι → Submodule ℝ V}
    {R S : Submodule ℝ V} {a : V ≃ₗ[ℝ] V}
variable {X : Submodule ℝ (R →L[ℝ] S)} {b : Basis (Fin (d+1)) ℝ R}
    {K : V →L[ℝ] V} {U : R →L[ℝ] S}

def constraints (J : Subgroup (V ≃ₗ[ℝ] V)) (R S : Submodule ℝ V) :
    Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {U | ∀ K ∈ MatrixGroup.principal J, ∀ A ∈ MatrixGroup.principal J,
    Transverse R K (A.comp R.subtypeL) → ∀ v : R,
      residual (name R S K (A.comp R.subtypeL)) K (U (A v.val)) = 0}
  zero_mem' := fun _ _ _ _ _ _ => by rw [LinearMap.zero_apply,map_zero]
  add_mem' := fun {U V} a b K k A m t v => by
    rw [LinearMap.add_apply,map_add,a K k A m t v,b K k A m t v,add_zero]
  smul_mem' := fun r U a K k A m t v => by
    rw [LinearMap.smul_apply,map_smul,a K k A m t v,smul_zero]

theorem mult_linear (h : Normalised H.horizontal vol B) (p : PolarGroup (fullGroup H.horizontal))
    (t : Graph.Flat e i R.subtypeL) (m : Preserves H B R) (s : Charts (fullGroup H.horizontal) X)
    (w : ∀ i, GraphLabel.Kernel X (b i))
    (z : blockAt H.horizontal B x a.toLinearMap) :
    a.toLinearMap ∈ constraints (fullGroup H.horizontal) R S := by
  let : MeasurableSpace R := borel R
  have : BorelSpace R := ⟨rfl⟩
  let ν : Measure R := Measure.addHaar
  obtain ⟨_,hf,hi⟩ := h.bilip
  intro K k A q u v
  have c : Carries (fullGroup H.horizontal) R (A.comp R.subtypeL) :=
    ⟨A,q,fun x => ⟨x.val,x.property,rfl⟩⟩
  have i := inj R q
  have r := blocks hf hi (flat t q) i p (closed_full H) w (family ν vol hf hi t q m s)
    h.attained (c.visible p i) z
  exact sub_eq_zero.mpr ((implies u (u.lies S)).mp (r K k) v)

end QINilpotent.PaperII.GraphLimit
