module
public import P101.SOS
public import P101.Transport
public import P101.Coordinates
public import P101.CertificateData

@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace P101.Storage
open SOS CertificateData

private theorem mon_weighted {x y : Nat → ℂ} {z : ℂ} (hz : z ≠ 0) (q : Nat → Int)
    (hxy : ∀ i < 8, y i = z^(q i) * x i) (m : Word)
    (hv : ∀ i ∈ m, i < 8) :
    mon y m = z^(m.map q).sum * mon x m := by
  induction m with
  | nil => simp [mon]
  | cons i m ih =>
    change y i * mon y m = z^(q i + (m.map q).sum) * (x i * mon x m)
    rw [hxy i (hv i (by simp)), ih (fun j hj => hv j (by simp [hj])), zpow_add₀ hz]
    ring

private theorem eval_congrOn {x y : Nat → ℂ} {p : Poly}
    (h : ∀ m n, (m,n) ∈ p → mon y m = mon x m) :
    eval y p = eval x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨m,n⟩
    rw [eval_cons, eval_cons, h m n (by simp), ih (fun m n hm => h m n (by simp [hm]))]

private theorem supported_word {m : Word} (hm : m ∈ words) :
    (∀ i ∈ m, i < 8) ∧ (m.map sectorCharge).sum = 0 ∧ (m.map spinCharge).sum = 0 := by
  have hv := List.all_eq_true.mp allValid m hm
  have hb := List.all_eq_true.mp allBalanced m hm
  simp [List.all_eq_true] at hv
  exact ⟨hv.2, by simpa [balanced] using hb⟩

private theorem eval_neutral {x y : Nat → ℂ} {z : ℂ} (hz : z ≠ 0) (q : Nat → Int)
    (hxy : ∀ i < 8, y i = z^(q i) * x i)
    (hq : ∀ m ∈ words, (m.map q).sum = 0) (weights : List Int) :
    eval y (words.zip weights) = eval x (words.zip weights) := by
  apply eval_congrOn
  intro m n hm
  have mem := (List.of_mem_zip hm).1
  rw [mon_weighted hz q hxy m (supported_word mem).1, hq m mem, zpow_zero, one_mul]

private theorem mon_flip {x y : Nat → ℂ}
    (hxy : ∀ i < 8, y i = (if i % 2 = 1 then -x i else x i))
    (m : Word) (hv : ∀ i ∈ m, i < 8) :
    mon y m = (-1:ℂ)^(m.countP (fun i => i % 2 == 1)) * mon x m := by
  induction m with
  | nil => simp [mon]
  | cons i m ih =>
    change y i * mon y m = _ * (x i * mon x m)
    rw [hxy i (hv i (by simp)), ih (fun j hj => hv j (by simp [hj]))]
    by_cases hi : i % 2 = 1 <;> simp [hi, pow_succ] <;> ring

private theorem eval_odd {x y : Nat → ℂ}
    (hxy : ∀ i < 8, y i = (if i % 2 = 1 then -x i else x i))
    (p : Poly) (h : ∀ m n, (m,n) ∈ p →
      (∀ i ∈ m, i < 8) ∧ (n = 0 ∨ oddMiddle m = true)) :
    eval y p = -eval x p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rcases a with ⟨m,n⟩
    obtain ⟨hv,hn|hm⟩ := h m n (by simp)
    · subst n
      simp [ih (fun m n hm => h m n (by simp [hm]))]
    · have ho : Odd (m.countP (fun i => i % 2 == 1)) := Nat.odd_iff.mpr (by simpa [oddMiddle] using hm)
      rw [eval_cons, eval_cons, mon_flip hxy m hv, ho.neg_one_pow, neg_one_mul, neg_re,
        ih (fun m n hm => h m n (by simp [hm]))]
      ring

private theorem mon_start {x : Nat → ℂ}
    (hx : ∀ i < 8, x i = if CertificateData.bright i then 0 else 1)
    (m : Word) (hv : ∀ i ∈ m, i < 8) :
    mon x m = if m.any CertificateData.bright then 0 else 1 := by
  induction m with
  | nil => simp [mon]
  | cons i m ih =>
    change x i * mon x m = _
    rw [hx i (hv i (by simp)), ih (fun j hj => hv j (by simp [hj]))]
    cases hi : CertificateData.bright i <;> simp [hi]

private theorem eval_start {x : Nat → ℂ}
    (hx : ∀ i < 8, x i = if CertificateData.bright i then 0 else 1)
    (p : Poly) (h : ∀ m n, (m,n) ∈ p → ∀ i ∈ m, i < 8) :
    eval x p = (initialNumerator p : ℝ) := by
  induction p with
  | nil => simp [initialNumerator]
  | cons a p ih =>
    rcases a with ⟨m,n⟩
    rw [eval_cons, mon_start hx m (h m n (by simp)), ih (fun m n hm => h m n (by simp [hm]))]
    change _ = (((if m.any CertificateData.bright then 0 else n) + initialNumerator p : Int) : ℝ)
    cases m.any CertificateData.bright <;> simp

private theorem rotate_coord {z : ℂ} (hz : ‖z‖ = 1) (s : State) (i : ℕ) (hi : i < 8) :
    coords (rotate z s) i = z^(spinCharge i) * coords s i := by
  interval_cases i <;> norm_num [spinCharge, CertificateData.bright, rotate_apply, Complex.inv_eq_conj hz]

private theorem reflected_end_coord {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) (hi : i < 8) :
    coords (flipSector (endState z)) i = z^(sectorCharge i) * coords startState i := by
  interval_cases i <;> norm_num [sectorCharge, flipSector_apply, endState, startState,
    Complex.inv_eq_conj hz]
  simp [← Complex.inv_eq_conj hz]

private theorem flip_coord (s : State) (i : ℕ) (hi : i < 8) :
    coords (flipSector s) i = if i%2 = 1 then -coords s i else coords s i := by
  interval_cases i <;> norm_num [flipSector_apply]

theorem node_gauge (row : List Int) : GaugeInvariant (fun s => eval (coords s) (words.zip row)) := by
  intro z hz s
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  exact eval_neutral hn spinCharge (rotate_coord hz s) (fun m hm => (supported_word hm).2.2) row

def rephase (z : ℂ) (s : State) : State :=
  ((z * s.1.1, z * s.1.2), (z^2 * s.2.1, z^2 * s.2.2))

theorem node_phase (row : List Int) {z : ℂ} (hz : ‖z‖ = 1) (s : State) :
    eval (coords (rephase z s)) (words.zip row) = eval (coords s) (words.zip row) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  apply eval_neutral hn sectorCharge _ (fun m hm => (supported_word hm).2.1) row
  intro i hi
  interval_cases i <;> norm_num [sectorCharge, rephase, Complex.inv_eq_conj hz]
  all_goals simp [← Complex.inv_eq_conj hz]

theorem node_reflected_end (row : List Int) {z : ℂ} (hz : ‖z‖ = 1) :
    eval (coords (flipSector (endState z))) (words.zip row) =
      eval (coords startState) (words.zip row) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  exact eval_neutral hn sectorCharge (reflected_end_coord hz) (fun m hm => (supported_word hm).2.1) row

theorem node_midpoint_odd (s : State) :
    eval (coords (flipSector s)) terminalPoly = -eval (coords s) terminalPoly := by
  apply eval_odd (flip_coord s)
  intro m n hm
  have mem := (List.of_mem_zip (show (m,n) ∈ words.zip terminalWeights from hm)).1
  exact ⟨(supported_word mem).1, by simpa using List.all_eq_true.mp midpointSupport (m,n) hm⟩

theorem node_initial : eval (coords startState) node00 = (initialNumerator node00 : ℝ) := by
  apply eval_start
  · intro i hi
    interval_cases i <;> norm_num [startState, CertificateData.bright]
  · intro m n hm
    exact (supported_word (List.of_mem_zip (show (m,n) ∈ words.zip weights00 from hm)).1).1

end P101.Storage
