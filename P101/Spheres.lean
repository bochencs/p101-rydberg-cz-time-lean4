module
public import P101.Coordinates
public import P101.SOS

@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace P101.Storage

theorem coords_valid (s : State) (hs : normalized s) : SOS.Valid (coords s) := by
  constructor
  · intro n
    by_cases h : n < 8
    · interval_cases n <;> simp [SOS.barIndex]
    · simp [SOS.barIndex, h, show ¬ n < 4 by omega, coords_out s (by omega : 8 ≤ n)]
  · intro k hk
    obtain ⟨h₁, h₂⟩ := hs
    have pair (z : ℂ) : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
    interval_cases k <;> norm_num [SOS.sphereNum, pair]
    · exact_mod_cast (show ‖s.1.1‖^2 = 1 - ‖s.1.2‖^2 by linarith)
    · exact_mod_cast (show ‖s.2.1‖^2 = 1 - ‖s.2.2‖^2 by linarith)

theorem coords_bounds (s : State) (hs : normalized s) (i : Nat) : ‖coords s i‖ ≤ 1 := by
  obtain ⟨ha,hb⟩ := hs
  by_cases hi : i < 8
  · interval_cases i <;> simp <;> nlinarith [sq_nonneg ‖s.1.1‖, sq_nonneg ‖s.1.2‖,
      sq_nonneg ‖s.2.1‖, sq_nonneg ‖s.2.2‖]
  · rw [coords_out s (by omega)]; norm_num

end P101.Storage
