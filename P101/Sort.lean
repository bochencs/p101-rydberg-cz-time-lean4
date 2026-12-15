module
public import Mathlib.Data.List.Sort

@[expose] public section
namespace P101.Sort

def merge (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, x::xs, y::ys =>
    if le x y then x :: merge le n xs (y::ys) else y :: merge le n (x::xs) ys

theorem merge_perm (le : α → α → Bool) (fuel : Nat) (l r : List α) :
    (merge le fuel l r).Perm (l ++ r) := by
  induction fuel generalizing l r with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp [merge]
    | cons x xs =>
      cases r with
      | nil => simp [merge]
      | cons y ys =>
        simp only [merge]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons y).trans
            ((List.Perm.swap x y _).trans (List.perm_middle.symm.cons x))

def pass (le : α → α → Bool) : List (List α) → List (List α)
  | a::b::tail => merge le (a.length+b.length) a b :: pass le tail
  | t => t

theorem pass_perm (le : α → α → Bool) (ts : List (List α)) :
    (pass le ts).flatten.Perm ts.flatten := by
  induction ts using pass.induct with
  | case1 a b tail ih =>
    simpa [pass, List.flatten_cons, List.append_assoc] using
      (merge_perm le (a.length+b.length) a b).append ih
  | case2 t h =>
    rcases t with _ | ⟨a,_ | ⟨b,t⟩⟩
    · rfl
    · rfl
    · exact (h a b t rfl).elim

def rounds (le : α → α → Bool) : Nat → List (List α) → List α
  | 0, ts => ts.flatten
  | _+1, [] => []
  | _+1, [t] => t
  | n+1, t::u::ts => rounds le n (pass le (t::u::ts))

theorem rounds_perm (le : α → α → Bool) (n : Nat) (ts : List (List α)) :
    (rounds le n ts).Perm ts.flatten := by
  induction n generalizing ts with
  | zero => rfl
  | succ n ih =>
    rcases ts with _ | ⟨t, _ | ⟨u,ts⟩⟩
    · rfl
    · simp [rounds]
    · exact (ih _).trans (pass_perm le _)

def sort (le : α → α → Bool) (xs : List α) := rounds le xs.length (xs.map fun a => [a])

theorem sort_perm (le : α → α → Bool) (xs : List α) : (sort le xs).Perm xs := by
  have flat : (xs.map fun a => [a]).flatten = xs := by induction xs <;> simp_all
  simpa [sort, flat] using rounds_perm le xs.length (xs.map fun a => [a])

end P101.Sort
