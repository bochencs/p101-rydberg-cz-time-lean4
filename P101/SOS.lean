module
public import P101.Sort
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Complex
open scoped ComplexConjugate BigOperators

namespace P101.SOS

abbrev Word := List Nat
abbrev Poly := List (Word × Int)

def mon (x : Nat → ℂ) (w : Word) : ℂ := (w.map x).prod

def eval (x : Nat → ℂ) (p : Poly) : ℝ :=
  (p.map fun (w,c) => (c : ℝ) * (mon x w).re).sum

@[simp] theorem eval_nil (x : Nat → ℂ) : eval x [] = 0 := rfl

@[simp] theorem eval_cons (x : Nat → ℂ) (w : Word) (c : Int) (p : Poly) :
    eval x ((w,c)::p) = (c : ℝ) * (mon x w).re + eval x p := rfl

@[simp] theorem eval_append (x : Nat → ℂ) (p q : Poly) :
    eval x (p ++ q) = eval x p + eval x q := by simp [eval]

def scale (c : Int) (p : Poly) : Poly := p.map fun (w,a) => (w,c*a)

@[simp] theorem eval_scale (x : Nat → ℂ) (c : Int) (p : Poly) :
    eval x (scale c p) = (c : ℝ) * eval x p := by
  induction p with
  | nil => simp [scale]
  | cons h _ ih =>
    rcases h with ⟨w,a⟩
    simp only [scale, List.map_cons, eval_cons, Int.cast_mul] at *
    rw [ih]; ring

def barIndex (n : Nat) := if n < 4 then n+4 else if n < 8 then n-4 else n
def sphereNum : Nat → Int
  | 0 => 441
  | 1 => 441
  | _ => 441

structure Valid (x : Nat → ℂ) : Prop where
  bar_eq : ∀ n, x (barIndex n) = conj (x n)
  sphere : ∀ k < 2, x k * x (k+4) =
    1 - (sphereNum k : ℂ) / 441 * (x (k+2) * x (k+6))

theorem mon_bar {x : Nat → ℂ} (h : Valid x) (w : Word) :
    mon x (w.map barIndex) = conj (mon x w) := by
  induction w with
  | nil => simp [mon]
  | cons a w ih =>
    change x (barIndex a) * mon x (w.map barIndex) = conj (x a * mon x w)
    rw [h.bar_eq, ih, map_mul]

@[simp] theorem mon_append (x : Nat → ℂ) (a b : Word) :
    mon x (a ++ b) = mon x a * mon x b := by simp [mon]

def wordLE : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a::as, b::bs => if a = b then wordLE as bs else a < b

def sortWord (w : Word) := Sort.sort (fun i j => i ≤ j) w

theorem mon_sort (x : Nat → ℂ) (w : Word) : mon x (sortWord w) = mon x w :=
  ((Sort.sort_perm _ w).map x).prod_eq

def canon (w : Word) :=
  let a := sortWord w
  let b := sortWord (w.map barIndex)
  if wordLE a b then a else b

theorem canon_re {x : Nat → ℂ} (h : Valid x) (w : Word) :
    (mon x (canon w)).re = (mon x w).re := by
  simp only [canon]
  split <;> rw [mon_sort]
  rw [mon_bar h, conj_re]

def pairSector (w : Word) : Option Nat :=
  [0,1].find? (fun k => w.contains k && w.contains (k+4))

theorem pairSector_spec {w : Word} {k : Nat} (e : pairSector w = some k) :
    k < 2 ∧ k ∈ w ∧ k+4 ∈ w := by
  have a := List.mem_of_find?_eq_some e
  have b := List.find?_some e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at a
  have hk : k < 2 := by rcases a with rfl | rfl <;> decide
  exact ⟨hk, by simpa using b⟩

def reduceWord : Nat → Word → Int → Poly
  | 0, w, c => [(canon w,c)]
  | fuel+1, w, c =>
    match pairSector w with
    | none => [(canon w,441^(fuel+1)*c)]
    | some k =>
      let rest := (w.erase k).erase (k+4)
      reduceWord fuel rest (441*c) ++
        reduceWord fuel ((k+2)::(k+6)::rest) (-(sphereNum k)*c)

theorem mon_erase {x : Nat → ℂ} {w : Word} {k : Nat} (h : k ∈ w) :
    mon x w = x k * mon x (w.erase k) :=
  ((List.perm_cons_erase h).map x).prod_eq

theorem eval_reduceWord {x : Nat → ℂ} (h : Valid x) (fuel : Nat) (w : Word) (c : Int) :
    eval x (reduceWord fuel w c) = (441 : ℝ)^fuel * c * (mon x w).re := by
  induction fuel generalizing w c with
  | zero => simp [reduceWord, canon_re h]
  | succ n ih =>
    rw [reduceWord]
    split
    next e => simp [canon_re h]
    next k e =>
      obtain ⟨hk, h₁, h₂⟩ := pairSector_spec e
      have hm : k+4 ∈ w.erase k := (List.mem_erase_of_ne (by omega)).mpr h₂
      rw [eval_append, ih, ih, mon_erase h₁, mon_erase hm]
      simp only [mon, List.map_cons, List.prod_cons, ← mul_assoc] at *
      rw [h.sphere k hk]
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_neg, sub_mul, one_mul, sub_re,
        Complex.mul_re, Complex.mul_im, div_ofNat_re, div_ofNat_im, Complex.intCast_re,
        Complex.intCast_im, pow_succ]
      ring

def addHead (t : Word × Int) : Poly → Poly
  | [] => if t.2 = 0 then [] else [t]
  | (w,c)::rest =>
    if t.1 = w then
      if t.2+c = 0 then rest else (w,t.2+c)::rest
    else if t.2 = 0 then (w,c)::rest else t::(w,c)::rest

theorem eval_addHead (x : Nat → ℂ) (t : Word × Int) (p : Poly) :
    eval x (addHead t p) = (t.2 : ℝ) * (mon x t.1).re + eval x p := by
  obtain ⟨u,a⟩ := t
  cases p with
  | nil => simp [addHead]; split <;> simp_all
  | cons v rest =>
    rcases v with ⟨w,c⟩
    simp only [addHead, eval_cons]
    split
    next e =>
      subst w
      split
      next e =>
        have v : (a : ℝ) + c = 0 := by exact_mod_cast e
        linear_combination -(mon x u).re * v
      next => simp only [eval_cons, Int.cast_add]; ring
    next =>
      split <;> simp_all

def collect (p : Poly) : Poly :=
  (Sort.sort (fun a b => wordLE a.1 b.1) p).foldr addHead []

theorem eval_collect (x : Nat → ℂ) (p : Poly) : eval x (collect p) = eval x p := by
  have aux (l : Poly) : eval x (l.foldr addHead []) = eval x l := by
    induction l with
    | nil => rfl
    | cons a l ih => rcases a with ⟨w,c⟩; simp [eval_addHead, ih]
  unfold collect
  rw [aux]
  exact ((Sort.sort_perm _ p).map _).sum_eq

def normalForm (p : Poly) : Poly := collect (p.flatMap fun (w,c) => reduceWord 4 w c)

theorem eval_normalForm {x : Nat → ℂ} (h : Valid x) (p : Poly) :
    eval x (normalForm p) = (441 : ℝ)^4 * eval x p := by
  rw [normalForm, eval_collect]
  induction p with
  | nil => simp
  | cons t p ih =>
    rcases t with ⟨w,c⟩
    simp only [List.flatMap_cons, eval_append, eval_reduceWord h, ih, eval_cons]
    ring

abbrev Row := Word × List Int

def dot : List Int → List Int → Int
  | a::as, b::bs => a*b + dot as bs
  | _, _ => 0

theorem dot_eq (as bs : List Int) (n : Nat) (len : as.length ≤ n) :
    (dot as bs : ℝ) = ∑ k ∈ Finset.range n, (as.getD k 0 : ℝ) * (bs.getD k 0 : ℝ) := by
  induction n generalizing as bs with
  | zero => simp_all [dot]
  | succ n ih =>
    cases as with
    | nil => simp [dot, List.getD_eq_getElem?_getD]
    | cons a as =>
      cases bs with
      | nil => simp [dot, List.getD_eq_getElem?_getD]
      | cons b bs =>
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero, dot, Int.cast_add, Int.cast_mul]
        rw [ih _ _ (by simpa using len)]
        ring

def gramPair (a b : Row) : Word × Int :=
  (a.1.map barIndex ++ b.1, dot a.2 b.2)

def gram : List Row → Poly
  | [] => []
  | a::as => gramPair a a :: scale 2 (as.map (gramPair a)) ++ gram as

def linear (x : Nat → ℂ) (k : Nat) (rows : List Row) : ℂ :=
  (rows.map fun a => (a.2.getD k 0 : ℂ) * mon x a.1).sum

theorem gramPair_eq {x : Nat → ℂ} (h : Valid x) (a b : Row) (n : Nat)
    (ha : a.2.length ≤ n) :
    eval x [gramPair a b] =
    ∑ k ∈ Finset.range n, (conj ((a.2.getD k 0 : ℂ) * mon x a.1) *
                                  ((b.2.getD k 0 : ℂ) * mon x b.1)).re := by
  simp only [gramPair, eval_cons, eval_nil, add_zero, mon_append, mon_bar h, dot_eq _ _ n ha,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_mul, Complex.mul_re, Complex.mul_im]
  ring

theorem gramCross_eq {x : Nat → ℂ} (h : Valid x) (a : Row) (rows : List Row) (n : Nat)
    (ha : a.2.length ≤ n) :
    eval x (rows.map (gramPair a)) =
    ∑ k ∈ Finset.range n, (conj ((a.2.getD k 0 : ℂ) * mon x a.1) * linear x k rows).re := by
  induction rows with
  | nil => simp [linear]
  | cons b rows ih =>
    have step : eval x ((b::rows).map (gramPair a)) =
        eval x [gramPair a b] + eval x (rows.map (gramPair a)) := by
      rw [← eval_append]; rfl
    rw [step, gramPair_eq h _ _ n ha, ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [linear, mul_add]

theorem gram_eq {x : Nat → ℂ} (h : Valid x) (rows : List Row) (n : Nat)
    (len : ∀ a ∈ rows, a.2.length ≤ n) :
    eval x (gram rows) = ∑ k ∈ Finset.range n, ‖linear x k rows‖^2 := by
  induction rows with
  | nil => simp [gram, linear]
  | cons a rows ih =>
    have ha := len a (.head _)
    have step : eval x (gram (a::rows)) =
        eval x [gramPair a a] + (eval x (scale 2 (rows.map (gramPair a))) + eval x (gram rows)) := by
      simp only [← eval_append]; rfl
    rw [step, eval_scale, gramPair_eq h _ _ n ha, gramCross_eq h _ _ n ha,
      ih (fun b hb => len b (.tail _ hb)), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ‖(a.2.getD i 0 : ℂ) * mon x a.1 + linear x i rows‖^2
    generalize (a.2.getD i 0 : ℂ) * mon x a.1 = v
    generalize linear x i rows = u
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
    ring

theorem normalForm_gram_nonneg {x : Nat → ℂ} (h : Valid x) (rows : List Row) :
    0 ≤ eval x (normalForm (gram rows)) := by
  rw [eval_normalForm h, gram_eq h rows (rows.map (fun a => a.2.length)).sum]
  · positivity
  · intro a ha
    exact List.single_le_sum (fun v _ => Nat.zero_le v) _ (List.mem_map_of_mem ha)


end P101.SOS
