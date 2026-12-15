module
public import P101.Dynamics
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
open Set
namespace P101

def cubic (y a b c d : ℝ) : ℝ :=
  (1-y)^3*a + 3*y*(1-y)^2*b + 3*y^2*(1-y)*c + y^3*d

private theorem cubic_deriv {x : ℝ} {y a b c d : ℝ → ℝ} {dy da db dc dd : ℝ}
    (hy : HasDerivAt y dy x) (ha : HasDerivAt a da x) (hb : HasDerivAt b db x)
    (hc : HasDerivAt c dc x) (hd : HasDerivAt d dd x) :
    HasDerivAt (fun t => cubic (y t) (a t) (b t) (c t) (d t))
      (cubic (y x)
        (da + 3*(b x-a x)*dy)
        (db + ((b x-a x)+2*(c x-b x))*dy)
        (dc + (2*(c x-b x)+(d x-c x))*dy)
        (dd + 3*(d x-c x)*dy)) x := by
  have comp := hy.const_sub 1
  apply (((((comp.pow 3).mul ha).add
    ((((hy.const_mul 3).mul (comp.pow 2)).mul hb))).add
    (((((hy.pow 2).const_mul 3).mul comp).mul hc))).add ((hy.pow 3).mul hd)).congr_deriv
  simp only [cubic, Pi.mul_apply, Pi.pow_apply]
  ring

/-- Bound for one degree-elevated Bernstein coefficient on a clock cell. -/
def NodalBound (f slope : State → ℝ) (budget : ℝ) : Prop :=
  ∀ s, normalized s → ∀ u : ℂ, ‖u‖ ≤ 1 → ∀ δ : ℝ,
    fderiv ℝ f s (velocity u δ s) + clockRate s * slope s ≤ budget * clockRate s

theorem bernstein_cell {lo hi budget : ℝ} (hw : lo < hi) {a b c d : State → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c) (hd : ContDiff ℝ 1 d)
    (ba : NodalBound a (fun s => 3*(b s-a s)/(hi-lo)) budget)
    (bb : NodalBound b (fun s => ((b s-a s)+2*(c s-b s))/(hi-lo)) budget)
    (bc : NodalBound c (fun s => (2*(c s-b s)+(d s-c s))/(hi-lo)) budget)
    (bd : NodalBound d (fun s => 3*(d s-c s)/(hi-lo)) budget) :
    Mesh lo hi (fun s => a s - budget * lo) (fun s => d s - budget * hi) := by
  let w := hi-lo
  have wpos : 0 < w := sub_pos.mpr hw
  let val := fun p : ℝ × State =>
    cubic ((p.1-lo)/w) (a p.2) (b p.2) (c p.2) (d p.2) - budget*p.1
  have smooth : ContDiff ℝ 1 val := by unfold val cubic; fun_prop
  have mesh := Mesh.ofLocal val hw.le smooth (by
    intro h hh s hs u hu δ
    let R := clockRate s
    let v := velocity u δ s
    let height := fun t : ℝ => h + t*R
    let line := fun t : ℝ => s + t • v
    have hheight : HasDerivAt height R 0 := by
      simpa [height] using (((hasDerivAt_id (0:ℝ)).mul_const R).const_add h)
    have hline : HasDerivAt line v 0 := by
      simpa [line] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add s)
    have node {f : State → ℝ} (hf : ContDiff ℝ 1 f) :
        HasDerivAt (fun t => f (line t)) (fderiv ℝ f s v) 0 :=
      (hf.differentiable one_ne_zero s).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line])
    have hy := (hheight.sub_const lo).div_const w
    have df := (cubic_deriv hy (node ha) (node hb) (node hc) (node hd)).sub
      (hheight.const_mul budget)
    have deriv := (smooth.differentiable one_ne_zero (h,s)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hheight.prodMk hline) (by simp [height, line])
    have eq := deriv.unique (show HasDerivAt
      (val ∘ fun t => (height t, line t)) _ 0 from df)
    rw [eq]
    have inside : (h-lo)/w ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hh.1) wpos.le,
      (div_le_one wpos).mpr (by dsimp [w]; linarith [hh.2])⟩
    have bound := bernstein inside (ba s hs u hu δ) (bb s hs u hu δ)
      (bc s hs u hu δ) (bd s hs u hu δ)
    apply sub_nonpos.mpr
    simpa only [height, line, zero_mul, add_zero, zero_smul, cubic, R, w, v, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using bound)
  simpa [val, cubic, w, wpos.ne', sub_ne_zero.mpr hw.ne'] using mesh

/-- Join a finite sequence of cells whose clock knots and endpoint traces agree. -/
theorem Mesh.chain (knot : ℕ → ℝ) (trace : ℕ → State → ℝ) {n : ℕ}
    (cells : ∀ i, i ≤ n → Mesh (knot i) (knot (i+1)) (trace i) (trace (i+1))) :
    Mesh (knot 0) (knot (n+1)) (trace 0) (trace (n+1)) := by
  induction n with
  | zero => exact cells 0 le_rfl
  | succ n ih =>
    exact (ih (fun i hi => cells i (Nat.le_succ_of_le hi))).join (cells (n+1) le_rfl)

end P101
