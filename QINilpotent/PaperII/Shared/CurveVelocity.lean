module

public import QINilpotent.PaperII.Shared.Velocity

/-! Paper II §2, red:contact. Along a Lipschitz curve through the
identity, every homogeneous coordinate of degree at least two has zero
derivative there. Apply this to left increments of the image curve. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

open Metric
variable [LocallyCompactSpace G] {t : ℝ} {c : ℝ → G}

theorem vertical_derivative {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : G → W} (hc : Continuous f) (zero : f 1 = 0)
    (hs : ∀ r : ℝ, 0 < r → ∀ g, f (D.δ r g) = (r^(j+2)) • f g)
    (bound : ∀ s, dist (c s) (c t) ≤ (K : ℝ) * dist s t) (ht : c t = 1) : HasDerivAt (fun s => f (c s)) 0 t := by
  obtain ⟨M,bd⟩ := homogeneous_bound hc zero hs
  have lim : Tendsto (fun h : ℝ => (M : ℝ) * (K : ℝ)^(j+2) * |h|^(j+1))
      (𝓝[≠] 0) (𝓝 0) := by
    have l := ((continuous_const.mul
      (continuous_abs.pow (j+1))) : Continuous (fun h : ℝ => (M : ℝ) * (K : ℝ)^(j+2) * |h|^(j+1)))
    simpa using! l.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine squeeze_zero_norm (fun h => ?_) lim
  rw [ht,zero,sub_zero,norm_smul,norm_inv,Real.norm_eq_abs]
  by_cases hz : h = 0
  · simp [hz]
  have hp := abs_pos.mpr hz
  have b := bound (t+h)
  rw [ht,Real.dist_eq,add_sub_cancel_left] at b
  rw [inv_mul_le_iff₀ hp]
  refine (bd _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg b (j+2))
    M.coe_nonneg).trans ?_)
  rw [mul_pow,pow_succ |h| (j+1)]
  exact le_of_eq (by ring)

variable [FiniteDimensional ℝ V] [IsIsometricSMul G G] {R : Triple V Z}

theorem productLaw.curve (law : productLaw C R) (lip : LipschitzWith K c)
    {y : V} (hp : HasDerivAt (fun s => P.p (c s)) y t) :
    Velocity (fun s => coords C ((c t)⁻¹ * c s)) t y 0 0 := by
  let d (s : ℝ) := (c t)⁻¹ * c s
  have hd : LipschitzWith (1*K) d := (isometry_mul_left (c t)⁻¹).lipschitzWith.comp lip
  have unit : d t = 1 := inv_mul_cancel _
  constructor
  · change HasDerivAt (fun s => P.p ((c t)⁻¹ * c s)) y t
    simp only [P.add]
    exact hp.const_add _
  · exact vertical_derivative (D := D) (j := 0) (f := fun x => (coords C x).2.1)
      (coords_cont C).snd.fst (by rw [law.unit]; rfl)
      (fun r hr g => by rw [coords_scale C hr]) (fun s => hd.dist_le_mul s t) unit
  · exact vertical_derivative (f := C.z) (j := 1) C.cz
      (congrArg (fun x : Coords V Z => x.2.2) law.unit) C.scale₃ (fun s => hd.dist_le_mul s t) unit

omit [LocallyCompactSpace G] [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem path_difference (P : Horizontal e D V) (x : G) (v : V) (s t : ℝ) :
    (path P x v s)⁻¹ * path P x v t = P.lift ((t-s) • v) := by
  rw [inv_mul_eq_iff_eq_mul,path,path,mul_assoc,Horizontal.lift,Horizontal.lift,Horizontal.lift,
    map_smul P.incl,map_smul P.incl,map_smul P.incl,← e.line,add_sub_cancel]

theorem productLaw.relative_velocity (law : productLaw C R) (x : G) (v : V)
    (lip : LipschitzWith K c) {y : V} (hp : HasDerivAt (fun s => P.p (c s)) y t) :
    let k := coords C ((path P x v t)⁻¹ * c t)
    Velocity (fun s => coords C ((path P x v s)⁻¹ * c s)) t (y-v)
      (-cross R v k.1 + (1/2 : ℝ) • cross R k.1 (y-v))
      (-k.2.1 v - (1/2 : ℝ) • k.2.1 (y-v) + (1/12 : ℝ) • cross R k.1 (y-v) k.1) := by
  let k := coords C ((path P x v t)⁻¹ * c t)
  let d (s : ℝ) := coords C ((c t)⁻¹ * c s)
  have he : (fun s => coords C ((path P x v s)⁻¹ * c s)) =
      (fun s => bch R (bch R ((t-s) • v,0,0) k) (d s)) := by
    funext s
    unfold k d
    rw [← law.axis,← path_difference P x v,← law,← law]
    simp only [mul_assoc,mul_inv_cancel_left]
  rw [he]
  exact (law.curve lip hp).move (by rw [inv_mul_cancel,law.unit]) k R v

end QINilpotent.PaperII
