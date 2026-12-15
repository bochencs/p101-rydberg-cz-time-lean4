module
public import P101.Route

@[expose] public section
namespace P101.Route
open SOS

inductive VectorTree where
  | empty
  | leaf (value : Int)
  | split (leftSize : Nat) (left right : VectorTree)

namespace VectorTree

def entries : VectorTree → List Int
  | empty => []
  | leaf v => [v]
  | split _ l r => l.entries ++ r.entries

def size : VectorTree → Nat
  | empty => 0
  | leaf _ => 1
  | split width _ r => width + r.size

def valid : VectorTree → Bool
  | empty | leaf _ => true
  | split width l r => (width == l.size) && l.valid && r.valid

def get : VectorTree → Nat → Int
  | empty, _ => 0
  | leaf v, i => if i = 0 then v else 0
  | split width l r, i => if i < width then l.get i else r.get (i-width)

theorem size_eq (t : VectorTree) (ht : t.valid = true) : t.size = t.entries.length := by
  induction t with
  | empty => rfl
  | leaf => rfl
  | split width l r ihl ihr =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at ht
    simp [size, entries, ht.1.1, ihl ht.1.2, ihr ht.2]

theorem get_eq (t : VectorTree) (ht : t.valid = true) (i : Nat) :
    t.get i = (t.entries[i]?).getD 0 := by
  induction t generalizing i with
  | empty => simp [get, entries]
  | leaf => cases i <;> simp [get, entries]
  | split width l r ihl ihr =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at ht
    have e := ht.1.1.trans (l.size_eq ht.1.2)
    simp only [get, entries, e]
    split
    next hi => rw [List.getElem?_append_left hi, ihl ht.1.2]
    next hi => rw [List.getElem?_append_right (by omega), ihr ht.2]

end VectorTree

def treeLayout (layout : Layout) (tree : VectorTree) : Poly :=
  layout.map fun (w,ts) => (w, groupValue tree.get ts)

theorem tree_normalized_eval {x : Nat → ℂ} (hx : Valid x) (p : Poly) (layout : Layout)
    (routed : routeKeysOK (p.map Prod.fst) layout = true) (tree : VectorTree)
    (ht : tree.valid = true) (dots : tree.entries = p.map Prod.snd) :
    eval x (treeLayout layout tree) = 441^4 * eval x p := by
  have same : tree.get = (fun i => ((p.map Prod.snd).toArray[i]?).getD 0) := by
    funext i
    simp [tree.get_eq ht, dots]
  simpa [treeLayout, same, applyLayout] using normalized_eval hx p layout routed

theorem tree_nonneg {x : Nat → ℂ} (hx : Valid x) (basis : List Word) (layout : Layout)
    (rows : List (List Int)) (sizes : basis.length = rows.length)
    (routed : routeOK basis layout = true) (tree : VectorTree)
    (ht : tree.valid = true) (dots : tree.entries = rowDots rows) :
    0 ≤ eval x (treeLayout layout tree) := by
  have same : tree.get = (fun i => ((rowDots rows).toArray[i]?).getD 0) := by
    funext i
    simp [tree.get_eq ht, dots]
  simpa [treeLayout, same, applyLayout] using route_nonneg hx basis layout rows sizes routed

end P101.Route
