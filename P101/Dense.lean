module
public import P101.SOS

@[expose] public section
namespace P101.Dense
open SOS

/-- A bit set selects one block's support in the common word order. -/
def select (mask : Nat) : List Word → List Word
  | [] => []
  | w::ws => if mask % 2 = 1 then w :: select (mask/2) ws else select (mask/2) ws

/-- Add one sparse row of coefficients to a dense partial sum. -/
def addRow (mask : Nat) (row : List Int) : List Int → List Int
  | [] => []
  | a::acc => if mask % 2 = 1 then
    (row.headD 0 + a) :: addRow (mask/2) row.tail acc
    else a :: addRow (mask/2) row acc

def assemble (width : Nat) : List (Nat × List Int) → List Int
  | [] => List.replicate width 0
  | (mask,row)::rows => addRow mask row (assemble width rows)

def aggregate (dictionary : List Word) (masks : List Nat) (rows : List (List Int)) : Poly :=
  dictionary.zip (assemble dictionary.length (masks.zip rows))

private theorem length_addRow (mask : Nat) (row acc : List Int) :
    (addRow mask row acc).length = acc.length := by
  induction acc generalizing mask row with
  | nil => rfl
  | cons a acc ih =>
    by_cases hm : mask % 2 = 1 <;> simp [addRow, hm, ih]

private theorem length_assemble (n : Nat) (rows : List (Nat × List Int)) :
    (assemble n rows).length = n := by
  induction rows with
  | nil => simp [assemble]
  | cons a rows ih => simp [assemble, length_addRow, ih]

private theorem eval_zero (x : Nat → ℂ) (ws : List Word) :
    eval x (ws.zip (List.replicate ws.length 0)) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.replicate_succ, ih]

private theorem eval_addRow (x : Nat → ℂ) (ws : List Word) (mask : Nat)
    (row acc : List Int) (hlen : acc.length = ws.length) :
    eval x (ws.zip (addRow mask row acc)) =
      eval x ((select mask ws).zip row) + eval x (ws.zip acc) := by
  induction ws generalizing mask row acc with
  | nil => simp [select]
  | cons w ws ih =>
    cases acc with
    | nil => simp at hlen
    | cons a acc =>
      have ht : acc.length = ws.length := by simpa using hlen
      by_cases hm : mask % 2 = 1
      · cases row with
        | nil => simp [addRow, select, hm, ih _ [] _ ht]
        | cons v vs =>
          simp only [addRow, select, hm, ite_true, List.headD_cons, List.tail_cons, List.zip_cons_cons,
            eval_cons, Int.cast_add, ih _ vs _ ht]
          ring
      · simp [addRow, select, hm, ih _ row _ ht]
        ring

theorem aggregate_nonneg {x : Nat → ℂ} (blocks : List Poly) (dictionary : List Word)
    (masks : List Nat) (rows : List (List Int))
    (supports : masks.map (fun mask => select mask dictionary) = blocks.map (List.map Prod.fst))
    (coefficients : rows = blocks.map (List.map Prod.snd))
    (h : ∀ p ∈ blocks, 0 ≤ eval x p) :
    0 ≤ eval x (aggregate dictionary masks rows) := by
  subst rows
  induction blocks generalizing masks with
  | nil =>
    have e : masks = [] := by simpa using supports
    simp [e, aggregate, assemble, eval_zero]
  | cons p blocks ih =>
    cases masks with
    | nil => simp at supports
    | cons mask masks =>
      simp only [List.map_cons, List.cons.injEq] at supports
      change 0 ≤ eval x (dictionary.zip (addRow mask (p.map Prod.snd) _))
      rw [eval_addRow _ _ _ _ _ (length_assemble ..), supports.1, ← List.zip_of_prod (xs := p) rfl rfl]
      exact add_nonneg (h p (by simp)) (ih masks supports.2 (fun q hq => h q (by simp [hq])))

/-- Add rows already aligned with the common dictionary. -/
def sumRows (width : Nat) : List (List Int) → List Int
  | [] => List.replicate width 0
  | r::rs => List.zipWith (· + ·) r (sumRows width rs)

private theorem length_sumRows (n : Nat) (rows : List (List Int))
    (h : ∀ r ∈ rows, r.length = n) : (sumRows n rows).length = n := by
  induction rows with
  | nil => simp [sumRows]
  | cons r rows ih =>
    simp [sumRows, h r (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem eval_sumPair (x : Nat → ℂ) (ws : List Word) (a b : List Int)
    (ha : a.length = ws.length) (hb : b.length = ws.length) :
    eval x (ws.zip (List.zipWith (·+·) a b)) = eval x (ws.zip a) + eval x (ws.zip b) := by
  induction ws generalizing a b with
  | nil => simp
  | cons w ws ih =>
    cases a with
    | nil => simp at ha
    | cons av a =>
      cases b with
      | nil => simp at hb
      | cons bv b =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, eval_cons, Int.cast_add,
          ih a b ha hb]
        ring

theorem sumRows_nonneg {x : Nat → ℂ} (dictionary : List Word) (rows : List (List Int))
    (sizes : ∀ a ∈ rows, a.length = dictionary.length)
    (h : ∀ a ∈ rows, 0 ≤ eval x (dictionary.zip a)) :
    0 ≤ eval x (dictionary.zip (sumRows dictionary.length rows)) := by
  induction rows with
  | nil => simp [sumRows, eval_zero]
  | cons a rows ih =>
    have sizes' := fun b hb => sizes b (List.mem_cons_of_mem a hb)
    rw [sumRows, eval_sumPair _ _ _ _ (sizes _ (by simp)) (length_sumRows _ _ sizes')]
    exact add_nonneg (h _ (by simp)) (ih sizes' (fun b hb => h b (List.mem_cons_of_mem a hb)))

end P101.Dense
