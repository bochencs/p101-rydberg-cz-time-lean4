module
public import P101.Dynamics

@[expose] public section
noncomputable section
open Set Complex
namespace P101

/-- The sign change in sector two commutes with the controlled equations. -/
def flipSector : State →L[ℝ] State :=
  (ContinuousLinearMap.id ℝ Spin).prodMap
    (-(ContinuousLinearMap.id ℝ Spin))

theorem flipSector_apply (s : State) :
    flipSector s = (s.1, -s.2) := rfl

theorem flipSector_normalized {s : State} (hs : normalized s) : normalized (flipSector s) := by
  simpa [normalized, flipSector_apply] using hs

theorem flipSector_clockRate (s : State) : clockRate (flipSector s) = clockRate s := by
  simp [clockRate]

theorem flipSector_velocity (u : ℂ) (d : ℝ) (s : State) :
    velocity (-u) (-d) (flipSector s) = -flipSector (velocity u d s) := by
  ext <;> simp [flipSector_apply, velocity, spinVelocity] <;> ring

private def reflection (c : ℝ) (p : ℝ × State) : ℝ × State :=
  (c - p.1, flipSector p.2)

private def reflectLinear : (ℝ × State) →L[ℝ] ℝ × State :=
  (-(ContinuousLinearMap.id ℝ ℝ)).prodMap flipSector

private theorem reflection_deriv (c : ℝ) (p : ℝ × State) :
    HasFDerivAt (reflection c) reflectLinear p := by
  convert ((hasFDerivAt_const (c, (0 : State)) p).add reflectLinear.hasFDerivAt) using 1
  · funext x
    ext <;> simp [reflection, reflectLinear, sub_eq_add_neg, flipSector_apply]
  · simp

theorem Mesh.reflect {a b : ℝ} {f g : State → ℝ} (m : Mesh a b f g) (cap shift : ℝ) :
    Mesh (cap - b) (cap - a) (fun s => -g (flipSector s) + shift)
      (fun s => -f (flipSector s) + shift) := by
  induction m with
  | join _ _ left right => exact right.join left
  | @piece a b val hab smooth bound =>
    let rev := fun p : ℝ × State => -val (reflection cap p) + shift
    have hrev : ContDiff ℝ 1 rev := by
      unfold rev reflection
      fun_prop
    have piece := Mesh.ofLocal rev (by linarith : cap - b ≤ cap - a) hrev (by
      intro h hmem s hs u hu d
      have hmem' : cap - h ∈ Icc a b := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have test := bound (cap - h) hmem' (flipSector s) (flipSector_normalized hs)
        (-u) (-d) 1 zero_lt_one (by simpa using hu)
      have der := (((smooth.differentiable one_ne_zero (reflection cap (h, s))).hasFDerivAt.comp
        (h,s) (reflection_deriv cap (h,s))).neg.add_const shift).fderiv
      rw [show fderiv ℝ rev (h,s) = _ from der]
      simp only [neg_apply, ContinuousLinearMap.comp_apply]
      rw [← map_neg]
      change fderiv ℝ val (cap-h, flipSector s) (-(-clockRate s, flipSector (velocity u d s))) ≤ 0
      simpa [flipSector_velocity, clockRate] using test)
    simpa [rev, reflection] using piece

theorem separates_of_half {mid budget : ℝ} {start bridge : State → ℝ}
    (half : Mesh 0 mid start (fun s => bridge s - budget * mid))
    (odd : ∀ s, bridge (flipSector s) = -bridge s)
    (margin : ∀ phase : ℂ, ‖phase‖ = 1 →
      start startState < -start (flipSector (endState phase)) - 2 * budget * mid) :
    Separates (2 * mid) := by
  have right := half.reflect (2 * mid) (-(2 * budget * mid))
  have eq : (fun s => -(bridge (flipSector s) - budget*mid) + -(2*budget*mid)) =
      (fun s => bridge s - budget*mid) := by
    funext s; rw [odd]; ring
  rw [eq, sub_zero, show 2 * mid - mid = mid by ring] at right
  refine ⟨_, _, half.join right, ?_⟩
  intro phase hp
  exact margin phase hp

end P101
