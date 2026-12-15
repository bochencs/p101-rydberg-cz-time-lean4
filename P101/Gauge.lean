module
public import P101.Dynamics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace P101

/-- Common phase rotation of the two bright amplitudes. -/
def rotate (w : ℂ) : State →L[ℝ] State :=
  let spin : Spin →L[ℝ] Spin := (ContinuousLinearMap.id ℝ ℂ).prodMap
    (ContinuousLinearMap.mul ℝ ℂ w)
  spin.prodMap spin

theorem rotate_apply (w : ℂ) (x : State) : rotate w x =
    ((x.1.1, w * x.1.2), (x.2.1, w * x.2.2)) := rfl

theorem rotate_normalized {w : ℂ} (hw : ‖w‖ = 1) {x : State} (hx : normalized x) :
    normalized (rotate w x) := by
  simpa [normalized, rotate_apply, norm_mul, hw] using hx

def GaugeInvariant (f : State → ℝ) : Prop := ∀ w : ℂ, ‖w‖ = 1 → ∀ x, f (rotate w x) = f x

theorem GaugeInvariant.differential {f : State → ℝ} (hf : GaugeInvariant f)
    (hd : Differentiable ℝ f) {w : ℂ} (hw : ‖w‖ = 1) (x v : State) :
    fderiv ℝ f (rotate w x) (rotate w v) = fderiv ℝ f x v := by
  have eqn : f ∘ rotate w = f := funext (hf w hw)
  have der := ((hd _).hasFDerivAt.comp x (rotate w).hasFDerivAt).fderiv
  rw [eqn] at der
  exact (congrArg (fun L : State →L[ℝ] ℝ => L v) der).symm

private theorem phase_cancel {w : ℂ} (hw : ‖w‖ = 1) : w * conj w = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hw]
  norm_num

theorem GaugeInvariant.unit_bound {f rhs : State → ℝ} (hf : GaugeInvariant f)
    (hr : GaugeInvariant rhs) (hd : Differentiable ℝ f)
    (bound : ∀ x, normalized x → fderiv ℝ f x (velocity 1 0 x) ≤ rhs x)
    (x : State) (hx : normalized x) (w : ℂ) (hw : ‖w‖ = 1) :
    fderiv ℝ f x (velocity w 0 x) ≤ rhs x := by
  let y := rotate (conj w) x
  have hy : normalized y := rotate_normalized (by simpa using hw) hx
  have hxy : rotate w y = x := by
    simp [y, rotate_apply, ← mul_assoc, phase_cancel hw]
  have hv : rotate w (velocity 1 0 y) = velocity w 0 x := by
    simp [y, rotate_apply, velocity, spinVelocity]
    (repeat' constructor) <;> ring
  have h := hf.differential hd hw y (velocity 1 0 y)
  rw [hxy, hv] at h
  rw [h, ← hxy, hr w hw]
  exact bound y hy

private theorem rotate_curve (x : State) :
    HasDerivAt (fun t : ℝ => rotate (exp ((t : ℂ) * I)) x)
      ((0, I * x.1.2), (0, I * x.2.2)) 0 := by
  have e : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * I)) I 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I).cexp
  have spin (g b : ℂ) := (hasDerivAt_const (0 : ℝ) g).prodMk (e.mul_const b)
  exact (spin _ _).prodMk (spin _ _)

theorem GaugeInvariant.detuning {f : State → ℝ} (hf : GaugeInvariant f)
    (hd : Differentiable ℝ f) (x : State) (δ : ℝ) :
    fderiv ℝ f x (velocity 0 δ x) = 0 := by
  let v : State := ((0, I * x.1.2), (0, I * x.2.2))
  have h := ((hd _).hasFDerivAt.comp_hasDerivAt 0 (rotate_curve x))
  have eqn : (fun t : ℝ => f (rotate (exp ((t : ℂ) * I)) x)) = fun _ => f x :=
    funext fun t => hf _ (norm_exp_ofReal_mul_I t) x
  change HasDerivAt (fun t : ℝ => f (rotate (exp ((t : ℂ) * I)) x)) _ 0 at h
  rw [eqn] at h
  have hz : fderiv ℝ f x v = 0 := by
    simpa [v, rotate_apply] using h.unique (hasDerivAt_const _ _)
  have vel : velocity 0 δ x = (-δ) • v := by
    simp [v, velocity, spinVelocity, Prod.smul_mk, real_smul]
    (repeat' constructor) <;> ring
  rw [vel, map_smul, hz, smul_zero]

/-- A unit-drive polynomial inequality extends to every admissible control and detuning. -/
theorem GaugeInvariant.disk_bound {f rhs : State → ℝ} (hf : GaugeInvariant f)
    (hr : GaugeInvariant rhs) (hd : Differentiable ℝ f)
    (bound : ∀ x, normalized x → fderiv ℝ f x (velocity 1 0 x) ≤ rhs x)
    (x : State) (hx : normalized x) (u : ℂ) (hu : ‖u‖ ≤ 1) (δ : ℝ) :
    fderiv ℝ f x (velocity u δ x) ≤ rhs x := by
  let w := exp ((u.arg : ℂ) * I)
  have hw : ‖w‖ = 1 := norm_exp_ofReal_mul_I _
  have hup : (‖u‖ : ℂ) * w = u := norm_mul_exp_arg_mul_I u
  have hp := hf.unit_bound hr hd bound x hx w hw
  have hm := hf.unit_bound hr hd bound x hx (-w) (by simpa using hw)
  have neg : velocity (-w) 0 x = -velocity w 0 x := by
    simp [velocity, spinVelocity]
    (repeat' constructor) <;> ring
  rw [neg, map_neg] at hm
  have vel : velocity u δ x = ‖u‖ • velocity w 0 x + velocity 0 δ x := by
    conv_lhs => rw [← hup]
    simp [velocity, spinVelocity, Prod.smul_mk, Prod.mk_add_mk, real_smul]
    (repeat' constructor) <;> ring
  rw [vel, map_add, hf.detuning hd x δ, add_zero, map_smul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
    (mul_le_of_le_one_left (by linarith) hu)

end P101
