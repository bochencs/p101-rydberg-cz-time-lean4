module
public import P101.Checker
public import P101.Spheres

@[expose] public section
noncomputable section
namespace P101.Cert
open SOS Route Storage CertificateData

theorem mon_bound {x : Nat → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) (w : Word) : ‖mon x w‖ ≤ 1 := by
  induction w with
  | nil => simp [mon]
  | cons i w ih =>
    change ‖x i * mon x w‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (hx i)

theorem cost_bound {x : Nat → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) (mult : Int)
    (keys : List Word) (lhs gram : List Int)
    (hl : lhs.length = keys.length) (hg : gram.length = keys.length) :
    (mult : ℝ) * eval x (keys.zip gram) ≤ eval x (keys.zip lhs) + cost mult lhs gram := by
  induction keys generalizing lhs gram with
  | nil => simp_all [cost]
  | cons w keys ih =>
    cases lhs with
    | nil => simp at hl
    | cons a lhs =>
      cases gram with
      | nil => simp at hg
      | cons b gram =>
        simp only [List.length_cons, Nat.succ.injEq] at hl hg
        have tail := ih lhs gram hl hg
        have small := (Complex.abs_re_le_norm _).trans (mon_bound hx w)
        have lower := neg_abs_le (((a - mult * b : Int) : ℝ) * (mon x w).re)
        rw [abs_mul] at lower
        have prod := mul_le_of_le_one_right (abs_nonneg ((a - mult * b : Int) : ℝ)) small
        have absEq (z : Int) : (z.natAbs : ℝ) = |(z : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        simp only [cost, List.zipWith_cons_cons, List.sum_cons, Nat.cast_add,
          absEq, List.zip_cons_cons, eval_cons] at tail ⊢
        simp only [Int.cast_sub, Int.cast_mul] at lower prod ⊢
        linarith

def allowance : ℝ := 400000000000000000000

set_option maxHeartbeats 1000000 in
theorem checked_bound {num width : Int} {center : List Int} {slope : Poly}
    (hw : 0 < width) (cert : Checked num width center slope) (s : State) (hs : normalized s) :
    -fderiv ℝ (fun x => eval (coords x) (words.zip center)) s (approxVelocity num s) ≤
      allowance + 100000000000000 * eval (coords s) slope / width := by
  obtain ⟨gram,tree,out,positive,checked⟩ := cert
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨keys,valid⟩,dots⟩,output⟩,hl⟩,hg⟩,mass⟩ := checked
  have hx := coords_valid s hs
  have eq := tree_normalized_eval hx (source num width center slope) flowLayout
    (by rw [keys]; exact flowRoute) tree valid dots
  rw [output] at eq
  have estimate := cost_bound (coords_bounds s hs) (1000000000000000000 * width)
    dictionary out gram hl hg
  rw [eq] at estimate
  have hp : 0 < (width : ℝ) := by exact_mod_cast hw
  have nonneg := mul_nonneg (show 0 ≤ ((1000000000000000000 * width : Int) : ℝ) by
    push_cast; positivity) (positive hx)
  have hmass : (cost (1000000000000000000 * width) out gram : ℝ) ≤
      30258287488800000000000000000000000000000000000000 * (width : ℝ) := by exact_mod_cast mass
  have result := nonneg.trans estimate
  simp only [source, eval_append, eval_scale, Int.cast_ofNat] at result
  rw [poly_drift, allowance]
  field_simp
  linarith

end P101.Cert
