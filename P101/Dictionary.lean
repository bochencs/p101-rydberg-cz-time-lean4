module
public import P101.Dense
public import P101.Lookup
public meta import P101.Literals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace P101.Cert
open SOS Route

def dictionary : List Word := wordVec% "[[],[0,0,0,0,5,5],[0,0,0,0,5,7],[0,0,0,0,7,7],[0,0,0,2,5,5],[0,0,0,2,5,7],[0,0,0,2,7,7],[0,0,0,5,6],[0,0,0,6,6,6],[0,0,0,6,7],[0,0,1,6,6,7],[0,0,1,7,7],[0,0,2,2,5,5],[0,0,2,2,5,7],[0,0,2,2,7,7],[0,0,2,5,6],[0,0,2,6,6,6],[0,0,2,6,7],[0,0,3,5,5],[0,0,3,5,6,6],[0,0,3,5,7],[0,0,3,6,6,7],[0,0,3,7,7],[0,0,5],[0,0,6,6],[0,0,7],[0,1,1,6,7,7],[0,1,2,6,6,7],[0,1,2,7,7],[0,1,3,6,7,7],[0,1,6,6,6],[0,1,6,7],[0,2,2,2,5,5],[0,2,2,2,5,7],[0,2,2,2,7,7],[0,2,2,5,6],[0,2,2,6,6,6],[0,2,2,6,7],[0,2,3,5,5],[0,2,3,5,6,6],[0,2,3,5,7],[0,2,3,6,6,7],[0,2,3,7,7],[0,2,5],[0,2,6,6],[0,2,7],[0,3,3,5,5,6],[0,3,3,5,6,7],[0,3,3,6,7,7],[0,3,5,6],[0,3,6,6,6],[0,3,6,7],[0,6],[1,1,1,7,7,7],[1,1,2,6,7,7],[1,1,3,7,7,7],[1,1,6,6,6,6],[1,1,6,6,7],[1,1,7,7],[1,2,2,6,6,7],[1,2,2,7,7],[1,2,3,6,7,7],[1,2,6,6,6],[1,2,6,7],[1,3,3,7,7,7],[1,3,6,6,6,6],[1,3,6,6,7],[1,3,7,7],[1,6,6],[1,7],[2,2,2,2,7,7],[2,2,2,6,6,6],[2,2,2,6,7],[2,2,3,6,6,7],[2,2,3,7,7],[2,2,6,6],[2,2,7],[2,3,3,6,7,7],[2,3,6,7],[2,6],[3,3,3,7,7,7],[3,3,7,7],[3,7]]"

theorem block_nonneg {x : Nat → ℂ} (hx : Valid x) (basis : List Word) (layout : Layout)
    (route : routeOK basis layout = true) (rows : List (List Int)) (tree : VectorTree)
    (output : List Int) (size : basis.length = rows.length) (valid : tree.valid = true)
    (dots : tree.entries = rowDots rows) (eq : treeLayout layout tree = dictionary.zip output) :
    0 ≤ eval x (dictionary.zip output) := by
  rw [← eq]
  exact tree_nonneg hx basis layout rows size route tree valid dots

end P101.Cert
