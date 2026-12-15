module
public import P101.SOS

@[expose] public section
namespace P101.Route
open SOS
abbrev Term := Nat × Word × Int
abbrev Layout := List (Word × List (Nat × Int))

def pairWords : List Word → List Word
  | [] => []
  | w::ws =>
    (w.map barIndex ++ w) :: (ws.map (fun v => w.map barIndex ++ v)) ++ pairWords ws

def rowDots : List (List Int) → List Int
  | [] => []
  | r::rs => dot r r :: (rs.map fun s => 2 * dot r s) ++ rowDots rs

theorem gramKeys (rows : List Row) : (gram rows).map Prod.fst = pairWords (rows.map Prod.fst) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp [gram, scale, gramPair, pairWords, List.map_map, Function.comp_def, ih]

theorem gramValues (rows : List Row) : (gram rows).map Prod.snd = rowDots (rows.map Prod.snd) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp [gram, scale, gramPair, rowDots, List.map_map, Function.comp_def, ih]

def sourceTerms : Nat → List Word → List Term
  | _, [] => []
  | k, w::ws => ((reduceWord 4 w 1).map fun (v,c) => (k,v,c)) ++ sourceTerms (k+1) ws

def layoutTerms (layout : Layout) : List Term :=
  layout.flatMap fun (w,terms) => terms.map fun (k,c) => (k,w,c)

def termLE (a b : Term) : Bool :=
  if a.1 != b.1 then a.1 < b.1 else
    if a.2.1 != b.2.1 then wordLE a.2.1 b.2.1 else a.2.2 ≤ b.2.2

def sorted (ts : List Term) := Sort.sort termLE ts

def routeKeysOK (keys : List Word) (layout : Layout) : Bool :=
  sorted (layoutTerms layout) == sorted (sourceTerms 0 keys)

def routeOK (basis : List Word) (layout : Layout) : Bool := routeKeysOK (pairWords basis) layout

def groupValue (d : Nat → Int) (terms : List (Nat × Int)) : Int :=
  (terms.map fun (k,c) => d k * c).sum

def applyLayout (layout : Layout) (dots : Array Int) : Poly :=
  layout.map fun (w,terms) => (w, groupValue (fun k => dots[k]?.getD 0) terms)

private def termValue (x : Nat → ℂ) (d : Nat → Int) (t : Term) : ℝ :=
  (d t.1 : ℝ) * t.2.2 * (mon x t.2.1).re

private theorem layout_eval (x : Nat → ℂ) (layout : Layout) (dots : Array Int) :
    eval x (applyLayout layout dots) =
      ((layoutTerms layout).map (termValue x (fun k => dots[k]?.getD 0))).sum := by
  induction layout with
  | nil => simp [applyLayout, layoutTerms]
  | cons h layout ih =>
    rcases h with ⟨w,ts⟩
    simp only [applyLayout, List.map_cons, eval_cons, layoutTerms, List.flatMap_cons,
      List.map_append, List.sum_append] at *
    rw [ih]
    congr 1
    induction ts with
    | nil => simp [groupValue]
    | cons t ts it =>
      obtain ⟨k,c⟩ := t
      simp only [groupValue, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul,
        termValue] at *
      rw [it]

private theorem source_eval {x : Nat → ℂ} (hx : Valid x) (p : Poly) (d : Nat → Int) (k : Nat)
    (items : ∀ i, d (k+i) = ((p.map Prod.snd)[i]?).getD 0) :
    ((sourceTerms k (p.map Prod.fst)).map (termValue x d)).sum = 441^4 * eval x p := by
  induction p generalizing k with
  | nil => simp [sourceTerms]
  | cons a p ih =>
    obtain ⟨w,c⟩ := a
    have head := items 0
    simp at head
    have tail (i : Nat) : d ((k+1)+i) = ((p.map Prod.snd)[i]?).getD 0 := by
      simpa only [List.map_cons, List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 i] using
        items (i+1)
    have aux (q : Poly) :
        ((q.map (fun (v,a) => (k,v,a))).map (termValue x d)).sum = (d k : ℝ) * eval x q := by
      induction q with
      | nil => simp
      | cons b q iq =>
        rcases b with ⟨v,a⟩
        simp only [List.map_cons, List.sum_cons, eval_cons, termValue, iq]; ring
    simp only [List.map_cons, sourceTerms, List.map_append, List.sum_append, aux, ih _ tail,
      eval_reduceWord hx, head, Int.cast_one, mul_one, eval_cons]
    ring

theorem normalized_eval {x : Nat → ℂ} (hx : Valid x) (p : Poly) (layout : Layout)
    (routed : routeKeysOK (p.map Prod.fst) layout = true) :
    eval x (applyLayout layout (p.map Prod.snd).toArray) = 441^4 * eval x p := by
  have perm : (layoutTerms layout).Perm (sourceTerms 0 (p.map Prod.fst)) := by
    apply (Sort.sort_perm termLE (layoutTerms layout)).symm.trans
    change (sorted (layoutTerms layout)).Perm _
    have e : sorted (layoutTerms layout) = sorted (sourceTerms 0 (p.map Prod.fst)) :=
      beq_iff_eq.mp routed
    rw [e]
    exact Sort.sort_perm _ _
  rw [layout_eval, (perm.map _).sum_eq, source_eval hx]
  simp

theorem route_nonneg {x : Nat → ℂ} (hx : Valid x) (basis : List Word) (layout : Layout)
    (rows : List (List Int)) (sizes : basis.length = rows.length)
    (checked : routeOK basis layout = true) :
    0 ≤ eval x (applyLayout layout (rowDots rows).toArray) := by
  let matrix := basis.zip rows
  have keys : matrix.map Prod.fst = basis := by simp [matrix, List.map_fst_zip, sizes]
  have vals : matrix.map Prod.snd = rows := by simp [matrix, List.map_snd_zip, sizes]
  have table : routeKeysOK ((gram matrix).map Prod.fst) layout = true := by
    simpa only [routeOK, gramKeys, keys] using checked
  have eq := normalized_eval hx (gram matrix) layout table
  rw [gramValues, vals] at eq
  rw [eq, ← eval_normalForm hx]
  exact normalForm_gram_nonneg hx matrix

end P101.Route
