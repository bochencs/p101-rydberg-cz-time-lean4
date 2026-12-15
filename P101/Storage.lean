module
public import P101.Coordinates
public import P101.SOS

@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace P101.Storage
open SOS

def driftWord (num : Int) : List Nat → List (List Nat × Int)
  | [] => []
  | i :: w => (partner i :: w, speed num i) ::
      (driftWord num w).map (fun (m, n) => (i :: m, n))

def applyWords (f : List Nat → List (List Nat × Int)) (p : List (List Nat × Int)) :=
  p.flatMap fun (w, n) => (f w).map fun (m, a) => (m, n*a)

def drift (num : Int) := applyWords (driftWord num)

def ceval (x : Nat → ℂ) (p : Poly) : ℂ :=
  (p.map fun (w,a) => (a : ℂ) * mon x w).sum

private theorem ceval_re (x : Nat → ℂ) (p : Poly) : (ceval x p).re = eval x p := by
  induction p with
  | nil => rfl
  | cons z t ih =>
    rcases z with ⟨w,a⟩
    change ((a : ℂ) * mon x w + ceval x t).re = _
    simp [Complex.mul_re, ih]

private theorem ceval_prefix (x : Nat → ℂ) (i : Nat) (p : Poly) :
    ceval x (p.map fun (w,a) => (i::w,a)) = x i * ceval x p := by
  induction p with
  | nil => simp [ceval]
  | cons z t ih =>
    rcases z with ⟨w,a⟩
    change (a : ℂ) * (x i * mon x w) + ceval x _ = x i * (a * mon x w + ceval x t)
    rw [ih]; ring

theorem mon_smooth (m : Word) : ContDiff ℝ 1 (fun x : State => mon (coords x) m) := by
  induction m with
  | nil => exact contDiff_const
  | cons i w ih => exact (coordMap i).contDiff.mul ih

theorem poly_smooth (p : Poly) : ContDiff ℝ 1 (fun x : State => eval (coords x) p) := by
  induction p with
  | nil => exact contDiff_const
  | cons z t ih =>
    rcases z with ⟨w,a⟩
    exact (contDiff_const.mul (Complex.reCLM.contDiff.comp (mon_smooth w))).add ih

private theorem along_mon (num : Int) (s : State) (m : Word) :
    HasDerivAt (fun t : ℝ => mon (coords (s + t • approxVelocity num s)) m)
      (ceval (coords s) (driftWord num m) / 2000000000000000000) 0 := by
  let v := approxVelocity num s
  have line : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add s)
  induction m with
  | nil => simpa [mon, ceval, driftWord] using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  | cons i m ih =>
    have d := ((coordMap i).hasFDerivAt.comp_hasDerivAt 0 line).mul ih
    convert d using 1
    · rfl
    change ((speed num i : ℂ) * (coords s (partner i) * mon (coords s) m) +
      ceval (coords s) ((driftWord num m).map _)) / 2000000000000000000 =
      coords (approxVelocity num s) i * mon (coords (s + (0:ℝ) • v)) m +
      coords (s + (0:ℝ) • v) i * (ceval (coords s) (driftWord num m) / 2000000000000000000)
    rw [ceval_prefix, coords_velocity]
    simp
    ring

theorem poly_drift (num : Int) (s : State) (p : Poly) :
    fderiv ℝ (fun x => eval (coords x) p) s (approxVelocity num s) =
      eval (coords s) (drift num p) / 2000000000000000000 := by
  let v := approxVelocity num s
  have line : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add s)
  have actual := ((poly_smooth p).differentiable one_ne_zero s).hasFDerivAt.comp_hasDerivAt_of_eq
    0 line (by simp)
  apply actual.unique
  clear actual line
  change HasDerivAt (fun t : ℝ => eval (coords (s + t • v)) p) _ 0
  induction p with
  | nil => simpa [eval, drift, applyWords] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons z p ih =>
    rcases z with ⟨w,a⟩
    have d := ((P101.reDeriv (along_mon num s w)).const_mul (a : ℝ)).add ih
    convert d using 1
    · rfl
    change eval _ (scale a (driftWord num w) ++ drift num p) / 2000000000000000000 = _
    simp [ceval_re, Complex.div_ofNat_re]
    ring

end P101.Storage
