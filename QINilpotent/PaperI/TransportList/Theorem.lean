module

public import QINilpotent.PaperI.TransportList.Windows
public import QINilpotent.PaperI.FreeModel.Substitution
public import QINilpotent.PaperI.TransportCocycle.Area

/-! Paper I §12, conditional area. The area equation follows from exact finite covariance and equal-length approximate primitives. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)} {cost : Dual ℝ U → ℝ → Prop}
variable [FiniteDimensional ℝ U] {r : Coeff e U} {R : Parallel e r.rows}
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {D : Submodule ℝ L}

open Geometry Transfer Detection

namespace InnerData

variable (h : InnerData R S F J D) {c : ℕ} (C : CentralFiltration e c)
include h P strong C

omit [J.Normal] in
theorem windows : ∃ u, ∀ Y ∈ D, Windows e S Y (F Y) (costOf e S J F) u := by
  let W := Free.model D (Nat.succ_pos c)
  let v := finBasis ℝ D
  let σ := weighted W.substitution v (fun _ => 1)
  have hs : Letters σ W.e W.i (fun _ => 1) := by
    refine ⟨fun _ => by norm_num,fun n Y => ?_⟩
    have q : (σ.linear W.e n).toLinearMap.comp W.i = ((2^n:ℝ)^(1:ℝ)) • W.i := by
      exact v.ext (fun j => (weighted_letters W.substitution v (fun _ => 1)
        (fun _ => by norm_num)).scale n j)
    exact LinearMap.congr_fun q Y
  let π := W.hom C (Nat.le_succ c) D.subtype
  have phys (Y : D) (t : ℝ) : π (W.e.exp (t • W.i Y)) = e.exp (t • (Y : L)) := by
    rw [← map_smul]
    exact (W.hom_generator C (Nat.le_succ c) D.subtype _).trans
      (congrArg e.exp (D.subtype.map_smul t Y))
  let _ : MeasurableSpace W.G := borel W.G
  let _ : BorelSpace W.G := ⟨rfl⟩
  let _ : MeasurableSpace W.L := borel W.L
  let _ : BorelSpace W.L := ⟨rfl⟩
  let _ : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  let ν : Measure W.G := Measure.haar
  have inv : IsInvInvariant ν := haar_inv W.e W.D ν W.H.smooth
  have add := haar_log W.e W.D ν W.H.smooth
  obtain ⟨φ,hφ⟩ := Returns.profile W.H (ν.map W.e.exp.symm) 0
  exact h.windows_of_test P strong W.H v hs (W.cont _ _ _) phys ν φ
    ((weight_mass add φ).trans hφ.unit)

theorem conditional_area {T : Triple U ℝ} {A : Submodule ℝ U}
    (hT : Compatible T r.r) (stable : Stable r.r A) (ideal : e.ideal D)
    (short : ∀ i ∈ A, T.T i ∈ shortPairs (costOf e S J F)) :
    ∃ area : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ, (∀ i Y, Good (area i Y)) ∧
      ∀ X (i : A) (Y : D), S.HasD e X (area i Y)
        (area ⟨r.r X i, stable X _ i.property⟩ Y +
        area i ⟨e.ad X Y, ideal X Y.property⟩ +
        (2:ℝ) • Q S J (bi (T.T i) (F X) (F Y))) := by
  obtain ⟨u,win⟩ := h.windows P strong C
  obtain ⟨a,lim⟩ := area_exists P strong C.smooth (fun _ hy => h.mem hy) win short
  exact ⟨a,fun i Y => (lim i Y).1,
    h.differential P strong C.smooth hT stable win short lim ideal⟩

end InnerData

end QINilpotent.PaperI.Transport
