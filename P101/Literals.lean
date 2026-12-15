module
public import P101.Lookup
public meta import Lean.Elab.Term
public meta import Lean.Data.Json

public section
open Lean Elab Term

private meta def readLiteral (s : TSyntax `str) (α : Type) [FromJson α] [ToExpr α] :
    TermElabM Expr := do
  let .ok j := Json.parse s.getString | throwError "invalid list encoding"
  let .ok (a : α) := fromJson? j | throwError "invalid list entry"
  return toExpr a

elab "intRows% " s:str : term => readLiteral s (List (List Int))
elab "intVec% " s:str : term => readLiteral s (List Int)
elab "wordVec% " s:str : term => readLiteral s (List (List Nat))
elab "polyData% " s:str : term => readLiteral s (List (List Nat × Int))
elab "layoutData% " s:str : term => readLiteral s (List (List Nat × List (Nat × Int)))

private meta def coefficientTree (a : Array Int) (start : Nat) : Nat → Expr
  | 0 => mkConst ``P101.Route.VectorTree.empty
  | 1 => mkApp (mkConst ``P101.Route.VectorTree.leaf) (toExpr (a[start]?.getD 0))
  | n+2 =>
    let left := (n+2)/2
    mkApp3 (mkConst ``P101.Route.VectorTree.split) (toExpr left)
      (coefficientTree a start left) (coefficientTree a (start+left) (n+2-left))
termination_by size => size

elab "tree% " s:str : term => do
  let .ok j := Json.parse s.getString | throwError "invalid integer encoding"
  let .ok (a : Array Int) := fromJson? j | throwError "invalid coefficient"
  return coefficientTree a 0 a.size
