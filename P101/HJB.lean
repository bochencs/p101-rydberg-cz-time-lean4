module
public import P101.Residual
public import P101.NodeSymmetry
public import P101.Cubic

@[expose] public section
noncomputable section
namespace P101.Cert
open SOS Storage CertificateData

def fraction : ℝ := 1000000000000000000 * Real.sqrt 2 - 1414213562373095048

theorem bracket : 0 ≤ fraction ∧ fraction ≤ 1 := by
  have low : (1414213562373095048 : ℝ) / 1000000000000000000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have high : Real.sqrt 2 ≤ (1414213562373095049 : ℝ) / 1000000000000000000 := by
    rw [Real.sqrt_le_iff]; norm_num
  unfold fraction
  constructor <;> linarith

theorem interpolate (s : State) : velocity 1 0 s =
    (1-fraction) • approxVelocity 1414213562373095048 s +
    fraction • approxVelocity 1414213562373095049 s := by
  simp [velocity, approxVelocity, spinVelocity, Prod.smul_mk, Prod.mk_add_mk,
    Complex.real_smul, fraction]
  (repeat' constructor) <;> ring

def store (row : List Int) (s : State) : ℝ := -eval (coords s) (words.zip row)

theorem smooth (row : List Int) : ContDiff ℝ 1 (store row) :=
  (poly_smooth (words.zip row)).neg

theorem verified_bound {width : Int} {center : List Int} {slope : Poly}
    (hw : 0 < width) (cert : Verified width center slope) (s : State) (hs : normalized s) :
    fderiv ℝ (store center) s (velocity 1 0 s) ≤
      allowance + 100000000000000 * eval (coords s) slope / width := by
  have low := checked_bound hw cert.1 s hs
  have high := checked_bound hw cert.2 s hs
  have der := (((poly_smooth (words.zip center)).differentiable one_ne_zero s).hasFDerivAt.neg).fderiv
  rw [show fderiv ℝ (store center) s = _ from der, interpolate, map_add, map_smul, map_smul]
  simp only [neg_apply, smul_eq_mul]
  obtain ⟨hlo,hhi⟩ := bracket
  have rem := sub_nonneg.mpr hhi
  linear_combination (1 - fraction) * low + fraction * high

theorem nodal {width back ahead : Int} {left center right : List Int}
    (hw : 0 < width) (cert : Verified width center (delta left center right back ahead))
    (gradient : State → ℝ)
    (eq : ∀ s, gradient s = -(100000000000000 *
      eval (coords s) (delta left center right back ahead) / width)) :
    NodalBound (store center) gradient allowance := by
  let rhs := fun s => allowance * clockRate s - clockRate s * gradient s
  have gauge : GaugeInvariant rhs := by
    intro z hz s
    simp only [rhs, clockRate, eq, delta, eval_append, eval_scale, node_gauge _ z hz s]
  have invariant : GaugeInvariant (store center) := by
    intro z hz s
    exact congrArg Neg.neg (node_gauge center z hz s)
  intro s hs u hu det
  apply (le_sub_iff_add_le).mp
  apply invariant.disk_bound gauge ((smooth center).differentiable one_ne_zero) _ s hs u hu det
  intro x hx
  simpa only [rhs, clockRate, eq, one_mul, mul_one, sub_neg_eq_add] using verified_bound hw cert x hx

def knot (tick : Int) : ℝ := tick / 100000000000000
def trace (tick : Int) (row : List Int) (s : State) := store row s - allowance * knot tick

set_option maxHeartbeats 1000000 in
theorem cell {lo hi width : Int} {prev a b c d next : List Int}
    (eq : hi - lo = width) (hw : 0 < width)
    (ha : Verified width a (delta prev a b 0 3))
    (hb : Verified width b (delta a b c 1 2))
    (hc : Verified width c (delta b c d 2 1))
    (hd : Verified width d (delta c d next 3 0)) :
    Mesh (knot lo) (knot hi) (trace lo a) (trace hi d) := by
  have step : knot hi - knot lo = (width : ℝ) / 100000000000000 := by
    rw [← eq, Int.cast_sub]; unfold knot; ring
  have ord : knot lo < knot hi := sub_pos.mp (step.symm ▸ (by positivity : (0 : ℝ) < width / 100000000000000))
  apply bernstein_cell ord (smooth a) (smooth b) (smooth c) (smooth d)
  · apply nodal hw ha
    intro s; rw [step]; simp [store, delta]; ring
  · apply nodal hw hb
    intro s; rw [step]; simp [store, delta]; ring
  · apply nodal hw hc
    intro s; rw [step]; simp [store, delta]; ring
  · apply nodal hw hd
    intro s; rw [step]; simp [store, delta]; ring

end P101.Cert
