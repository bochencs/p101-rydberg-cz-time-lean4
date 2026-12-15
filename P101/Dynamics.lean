module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ComplexConjugate
namespace P101

variable {T time : ℝ} {drive : ℝ → ℂ} {det : ℝ → ℝ}

structure Sector where
  ground : ℝ → ℂ
  bright : ℝ → ℂ

def Sector.Flow (state : Sector) (weight : ℝ) (drive : ℝ → ℂ) (det : ℝ → ℝ) (time : ℝ) :=
  HasDerivAt state.ground (-(weight : ℂ) * conj (drive time) * state.bright time / 2) time ∧
  HasDerivAt state.bright (weight * drive time * state.ground time / 2 - I * det time * state.bright time) time

structure Evolves (state : Sector) (weight T : ℝ) (drive : ℝ → ℂ) (det : ℝ → ℝ) : Prop where
  ground : AbsolutelyContinuousOnInterval state.ground 0 T
  bright : AbsolutelyContinuousOnInterval state.bright 0 T
  start : state.ground 0 = 1
  dark : state.bright 0 = 0
  flow : ∀ᵐ time : ℝ, time ∈ uIcc 0 T → state.Flow weight drive det time

structure Gate (first second : Sector) (T bound : ℝ) (drive : ℝ → ℂ) (det : ℝ → ℝ) : Prop where
  duration : 0 ≤ T
  control : ∀ᵐ time : ℝ, time ∈ uIcc 0 T → ‖drive time‖ ≤ bound
  one : Evolves first 1 T drive det
  two : Evolves second (Real.sqrt 2) T drive det
  target : ∃ phase : ℂ, ‖phase‖ = 1 ∧ first.ground T = phase ∧ second.ground T = -phase^2 ∧
    first.bright T = 0 ∧ second.bright T = 0

structure Regular (func : ℝ → ℂ) (T : ℝ) : Prop where
  realPart : AbsolutelyContinuousOnInterval (fun time => (func time).re) 0 T
  imagPart : AbsolutelyContinuousOnInterval (fun time => (func time).im) 0 T

variable {left right : ℝ → ℂ}

theorem regular (hyp : AbsolutelyContinuousOnInterval left 0 T) : Regular left T :=
  ⟨reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hyp,
   imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hyp⟩

theorem Regular.mul (hl : Regular left T) (hr : Regular right T) :
    Regular (fun time => left time * right time) T := by
  constructor
  · simp only [mul_re]
    exact (hl.realPart.mul hr.realPart).sub (hl.imagPart.mul hr.imagPart)
  · simp only [mul_im]
    exact (hl.realPart.mul hr.imagPart).add (hl.imagPart.mul hr.realPart)

theorem Regular.bar (hl : Regular left T) : Regular (fun time => conj (left time)) T := by
  refine ⟨hl.realPart, ?_⟩
  simpa [Function.comp_def, Pi.mul_def] using hl.imagPart.const_mul (-1)

theorem Regular.squared (hl : Regular left T) :
    AbsolutelyContinuousOnInterval (fun time => ‖left time‖^2) 0 T := by
  simpa only [mul_conj, ofReal_re, normSq_eq_norm_sq] using (hl.mul hl.bar).realPart

theorem barDeriv {value : ℂ} (hyp : HasDerivAt left value time) :
    HasDerivAt (fun arg => conj (left arg)) (conj value) time :=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt time hyp

theorem reDeriv {value : ℂ} (hyp : HasDerivAt left value time) :
    HasDerivAt (fun arg => (left arg).re) value.re time :=
  reCLM.hasFDerivAt.comp_hasDerivAt time hyp

theorem sqDeriv {value : ℂ} (hyp : HasDerivAt left value time) :
    HasDerivAt (fun arg => ‖left arg‖^2) (value * conj (left time) + left time * conj value).re time := by
  simpa only [Pi.mul_apply, mul_conj, ofReal_re, normSq_eq_norm_sq] using
    reDeriv (hyp.mul (barDeriv hyp))

theorem Evolves.normalized {state : Sector} {weight : ℝ} (hyp : Evolves state weight T drive det)
    (mem : time ∈ uIcc 0 T) : ‖state.ground time‖^2 + ‖state.bright time‖^2 = 1 := by
  have ac := (regular hyp.ground).squared.add (regular hyp.bright).squared
  obtain ⟨value, eq⟩ := ac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hyp.flow] with arg flow inside
    obtain ⟨hg, hb⟩ := flow inside
    convert (sqDeriv hg).add (sqDeriv hb) using 1
    simp only [add_re, sub_re, sub_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im,
      neg_re, neg_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
    ring)
  have init := eq 0 left_mem_uIcc
  simp [hyp.start, hyp.dark] at init
  exact (eq time mem).trans init.symm

variable {first second : Sector} {bound : ℝ}

abbrev Spin := ℂ × ℂ
abbrev State := Spin × Spin

def spinVelocity (weight : ℝ) (control : ℂ) (delta : ℝ) (spin : Spin) : Spin :=
  (-(weight : ℂ) * conj control * spin.2 / 2, weight * control * spin.1 / 2 - I * delta * spin.2)

def velocity (control : ℂ) (delta : ℝ) (state : State) : State :=
  (spinVelocity 1 control delta state.1, spinVelocity (Real.sqrt 2) control delta state.2)

def clockRate (_state : State) : ℝ := 1

def normalized (state : State) : Prop :=
  ‖state.1.1‖^2 + ‖state.1.2‖^2 = 1 ∧ ‖state.2.1‖^2 + ‖state.2.2‖^2 = 1

def startState : State := ((1, 0), (1, 0))
def endState (phase : ℂ) : State := ((phase, 0), (-phase^2, 0))

inductive Mesh : ℝ → ℝ → (State → ℝ) → (State → ℝ) → Prop where
  | piece {lo hi : ℝ} (val : ℝ × State → ℝ) (ordered : lo ≤ hi) (smooth : ContDiff ℝ 1 val)
      (localBound : ∀ height ∈ Icc lo hi, ∀ state, normalized state → ∀ control : ℂ,
        ∀ delta : ℝ, ∀ factor : ℝ, 0 < factor → ‖control‖ ≤ factor →
          fderiv ℝ val (height, state) (factor * clockRate state, velocity control delta state) ≤ 0) :
      Mesh lo hi (fun state => val (lo, state)) (fun state => val (hi, state))
  | join {lo mid hi : ℝ} {start center finish : State → ℝ}
      (before : Mesh lo mid start center) (after : Mesh mid hi center finish) :
      Mesh lo hi start finish

theorem Mesh.ordered {lo hi : ℝ} {start finish : State → ℝ} (mesh : Mesh lo hi start finish) :
    lo ≤ hi := by
  induction mesh with
  | piece _ ordered => exact ordered
  | join _ _ ihLeft ihRight => exact ihLeft.trans ihRight

theorem pairAC {SpaceA SpaceB : Type} [NormedAddCommGroup SpaceA] [NormedSpace ℝ SpaceA]
    [NormedAddCommGroup SpaceB] [NormedSpace ℝ SpaceB] {func : ℝ → SpaceA} {other : ℝ → SpaceB}
    (ha : AbsolutelyContinuousOnInterval func 0 T) (hb : AbsolutelyContinuousOnInterval other 0 T) :
    AbsolutelyContinuousOnInterval (fun arg => (func arg, other arg)) 0 T := by
  have leftAC := (ContinuousLinearMap.inl ℝ SpaceA SpaceB).lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have rightAC := (ContinuousLinearMap.inr ℝ SpaceA SpaceB).lipschitzWith.comp_absolutelyContinuousOnInterval hb
  simpa [Function.comp_def, Pi.add_def, Prod.mk_add_mk] using leftAC.add rightAC

theorem Mesh.transport {lo hi factor : ℝ} {start finish : State → ℝ} (mesh : Mesh lo hi start finish)
    {clock : ℝ → ℝ} {path : ℝ → State} (scale : 0 < factor)
    (ac : AbsolutelyContinuousOnInterval (fun arg => (clock arg, path arg)) 0 T)
    (cont : ContinuousOn clock (Icc 0 T)) (mono : MonotoneOn clock (Icc 0 T))
    (valid : ∀ arg ∈ Icc 0 T, normalized (path arg))
    (motion : ∀ᵐ arg : ℝ, arg ∈ Icc 0 T → ‖drive arg‖ ≤ factor ∧
      HasDerivAt (fun time => (clock time, path time))
        (factor * clockRate (path arg), velocity (drive arg) (det arg) (path arg)) arg)
    {beginTime endTime : ℝ} (lower : 0 ≤ beginTime) (order : beginTime ≤ endTime)
    (upper : endTime ≤ T) (init : clock beginTime = lo) (last : clock endTime = hi) :
    finish (path endTime) ≤ start (path beginTime) := by
  induction mesh generalizing beginTime endTime with
  | @join lo mid hi start center finish before after ihLeft ihRight =>
    have between : mid ∈ Icc (clock beginTime) (clock endTime) := by
      rw [init, last]; exact ⟨before.ordered, after.ordered⟩
    obtain ⟨cut, range, eq⟩ := intermediate_value_Icc order
      (cont.mono (Icc_subset_Icc lower upper)) between
    exact (ihRight (lower.trans range.1) range.2 upper eq last).trans
      (ihLeft lower range.1 (range.2.trans upper) init eq)
  | @piece lo hi val ordered smooth localBound =>
    let curve := fun arg => (clock arg, path arg)
    have subset := Icc_subset_Icc lower upper
    have sub : uIcc beginTime endTime ⊆ uIcc 0 T := by
      rw [uIcc_of_le order, uIcc_of_le (lower.trans (order.trans upper))]; exact subset
    have traj : AbsolutelyContinuousOnInterval curve beginTime endTime := ac.mono sub
    obtain ⟨_, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_uIcc.image_of_continuousOn traj.continuousOn)
      smooth.locallyLipschitz.locallyLipschitzOn
    have eval := lip.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) traj
    have le : ∫ arg in beginTime..endTime, deriv (val ∘ curve) arg ≤
        ∫ _arg in beginTime..endTime, (0 : ℝ) := by
      apply intervalIntegral.integral_mono_ae_restrict order eval.intervalIntegrable_deriv
        intervalIntegrable_const
      unfold Filter.EventuallyLE
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [motion] with arg flow inside
      have mem := subset inside
      obtain ⟨control, derivative⟩ := flow mem
      have limits : clock arg ∈ Icc lo hi := by
        rw [← init, ← last]
        exact ⟨mono (subset (left_mem_Icc.mpr order)) mem inside.1,
          mono mem (subset (right_mem_Icc.mpr order)) inside.2⟩
      have diff := (smooth.differentiable one_ne_zero (curve arg)).hasFDerivAt
      exact (diff.comp_hasDerivAt arg derivative).deriv.le.trans
        (localBound _ limits _ (valid arg mem) _ _ _ scale control)
    rw [eval.integral_deriv_eq_sub] at le
    simpa [curve, init, last, sub_nonpos] using le

def Separates (cap : ℝ) : Prop := ∃ start finish : State → ℝ,
  Mesh 0 cap start finish ∧ ∀ phase : ℂ, ‖phase‖ = 1 → start startState < finish (endState phase)

set_option maxHeartbeats 1500000 in
theorem Gate.ofMesh (gate : Gate first second T bound drive det) {cap : ℝ}
    (positive : 0 < cap) (cert : Separates cap) : cap < T * bound := by
  by_contra! short
  obtain ⟨phase, unit, endA, endB, darkA, darkB⟩ := gate.target
  have ht : 0 < T := by
    refine gate.duration.lt_of_ne ?_
    intro eq
    rw [← eq, gate.one.start] at endA
    rw [← eq, gate.two.start, ← endA] at endB
    norm_num at endB
  let factor := cap / T
  have scale : 0 < factor := div_pos positive ht
  have disk : bound ≤ factor := (le_div_iff₀ ht).mpr (by linarith)
  let clock := fun arg : ℝ => factor * arg
  let path := fun arg => ((first.ground arg, first.bright arg), (second.ground arg, second.bright arg))
  have clockAC : AbsolutelyContinuousOnInterval clock 0 T :=
    (show ContDiffOn ℝ 1 clock (uIcc 0 T) by unfold clock; fun_prop).absolutelyContinuousOnInterval
  have pathAC := pairAC (pairAC gate.one.ground gate.one.bright) (pairAC gate.two.ground gate.two.bright)
  have valid : ∀ arg ∈ Icc 0 T, normalized (path arg) := by
    rw [← uIcc_of_le gate.duration]
    exact fun _ mem => ⟨gate.one.normalized mem, gate.two.normalized mem⟩
  have motion : ∀ᵐ arg : ℝ, arg ∈ Icc 0 T → ‖drive arg‖ ≤ factor ∧
      HasDerivAt (fun time => (clock time, path time))
        (factor * clockRate (path arg), velocity (drive arg) (det arg) (path arg)) arg := by
    rw [← uIcc_of_le gate.duration]
    filter_upwards [gate.control, gate.one.flow, gate.two.flow] with arg control ha hb inside
    exact ⟨(control inside).trans disk, ((hasDerivAt_id arg).const_mul factor).prodMk
      (((ha inside).1.prodMk (ha inside).2).prodMk ((hb inside).1.prodMk (hb inside).2))⟩
  obtain ⟨start, finish, mesh, sep⟩ := cert
  have last : clock T = cap := div_mul_cancel₀ _ ht.ne'
  have result := mesh.transport (path := path) (drive := drive) (det := det) scale (pairAC clockAC pathAC) (by unfold clock; fun_prop)
    (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h scale.le) valid motion
    le_rfl gate.duration le_rfl (mul_zero _) last
  have startEq : path 0 = startState := by
    simp [path, startState, gate.one.start, gate.two.start, gate.one.dark, gate.two.dark]
  have finishEq : path T = endState phase := by simp [path, endState, endA, endB, darkA, darkB]
  rw [startEq, finishEq] at result
  exact (sep phase unit).not_ge result

theorem Mesh.ofLocal {lo hi : ℝ} (val : ℝ × State → ℝ) (ordered : lo ≤ hi)
    (smooth : ContDiff ℝ 1 val)
    (bound : ∀ height ∈ Icc lo hi, ∀ state, normalized state → ∀ control : ℂ,
      ‖control‖ ≤ 1 → ∀ delta : ℝ,
        fderiv ℝ val (height, state) (clockRate state, velocity control delta state) ≤ 0) :
    Mesh lo hi (fun state => val (lo, state)) (fun state => val (hi, state)) := by
  apply Mesh.piece val ordered smooth
  intro height inside state valid control delta factor pos disk
  have nonzero : (factor : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have unit : ‖control / (factor : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
    exact (div_le_one pos).mpr disk
  have rescale : (factor * clockRate state, velocity control delta state) =
      factor • (clockRate state, velocity (control / factor) (delta / factor) state) := by
    ext <;> simp [velocity, spinVelocity, Complex.real_smul, map_div₀] <;>
      field_simp
  rw [rescale, map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos pos.le (bound _ inside _ valid _ unit _)

theorem bernstein {xx bound first second third fourth : ℝ} (inside : xx ∈ Icc (0 : ℝ) 1)
    (ha : first ≤ bound) (hb : second ≤ bound) (hc : third ≤ bound) (hd : fourth ≤ bound) :
    (1 - xx)^3 * first + 3 * xx * (1 - xx)^2 * second + 3 * xx^2 * (1 - xx) * third +
      xx^3 * fourth ≤ bound := by
  have pos := inside.1
  have tailPos := sub_nonneg.mpr inside.2
  linear_combination (1 - xx)^3 * ha + 3 * xx * (1 - xx)^2 * hb +
    3 * xx^2 * (1 - xx) * hc + xx^3 * hd



end P101
