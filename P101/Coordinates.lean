module
public import P101.Gauge
public import P101.SOS

@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace P101.Storage

def spinA := ContinuousLinearMap.fst ℝ Spin Spin
def spinB := ContinuousLinearMap.snd ℝ Spin Spin
def ground := ContinuousLinearMap.fst ℝ ℂ ℂ
def bright := ContinuousLinearMap.snd ℝ ℂ ℂ

def baseCoord : Nat → State →L[ℝ] ℂ
  | 0 => ground.comp spinA
  | 1 => ground.comp spinB
  | 2 => bright.comp spinA
  | 3 => bright.comp spinB
  | _ => 0

def coordMap (i : Nat) : State →L[ℝ] ℂ :=
  if i < 4 then baseCoord i else if i < 8 then conjCLE.toContinuousLinearMap.comp (baseCoord (i-4))
  else 0

def coords (x : State) (i : Nat) := coordMap i x

@[simp] theorem coords_ground1 (x : State) : coords x 0 = x.1.1 := rfl
@[simp] theorem coords_ground2 (x : State) : coords x 1 = x.2.1 := rfl
@[simp] theorem coords_bright1 (x : State) : coords x 2 = x.1.2 := rfl
@[simp] theorem coords_bright2 (x : State) : coords x 3 = x.2.2 := rfl

theorem coords_conj (x : State) {i : Nat} (hi : i < 4) :
    coords x (i+4) = conj (coords x i) := by
  simp [coords, coordMap, hi, show ¬ i+4 < 4 by omega, show i+4 < 8 by omega]

@[simp] theorem coords_bar0 (x : State) : coords x 4 = conj (coords x 0) := coords_conj (i := 0) x (by decide)
@[simp] theorem coords_bar1 (x : State) : coords x 5 = conj (coords x 1) := coords_conj (i := 1) x (by decide)
@[simp] theorem coords_bar2 (x : State) : coords x 6 = conj (coords x 2) := coords_conj (i := 2) x (by decide)
@[simp] theorem coords_bar3 (x : State) : coords x 7 = conj (coords x 3) := coords_conj (i := 3) x (by decide)

theorem coords_out (x : State) {i : Nat} (hi : 8 ≤ i) : coords x i = 0 := by
  simp [coords, coordMap, show ¬ i < 4 by omega, show ¬ i < 8 by omega]

def approxVelocity (num : Int) (state : State) : State :=
  (spinVelocity 1 1 0 state.1, spinVelocity (num / 1000000000000000000) 1 0 state.2)

def speed (num : Int) (i : Nat) : Int :=
  match i % 4 with
  | 0 => -1000000000000000000
  | 1 => -num
  | 2 => 1000000000000000000
  | _ => num

def partner (i : Nat) := if i % 4 < 2 then i + 2 else i - 2

theorem coords_velocity (num : Int) (x : State) (i : Nat) : coords (approxVelocity num x) i =
    (speed num i : ℂ) / 2000000000000000000 * coords x (partner i) := by
  by_cases hi : i < 8
  · interval_cases i <;> norm_num [speed, partner, approxVelocity, spinVelocity, map_div₀, map_ofNat] <;> ring
  · rw [coords_out _ (by omega), coords_out _ (by unfold partner; split <;> omega), mul_zero]

end P101.Storage
