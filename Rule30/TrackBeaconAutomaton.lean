import Rule30.TrackBeaconDigest

/-! The transition function of any finite automaton on the queue
word is itself a finite summary, simultaneously for all start states. -/
namespace Rule30.TrackBeacon.Residue
set_option Elab.async false

abbrev Automaton (n : Nat) := Fin n → Bool → Fin n

namespace Automaton
variable {n : Nat} (a : Automaton n)

def pack : List (Fin n) → Nat
  | [] => 0
  | i::u => i.val+n*pack u

theorem bounded (u : List (Fin n)) : pack u<n^u.length := by
  induction u with
  | nil => simp [pack]
  | cons i u ih =>
    have g := Nat.mul_le_mul_left n ih
    rw [Nat.mul_succ] at g
    rw [pack,List.length_cons,Nat.pow_succ']
    omega

theorem unique {u v : List (Fin n)} (s : u.length=v.length) (e : pack u=pack v) : u=v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons => simp at s
  | cons i u ih =>
    cases v with
    | nil => simp at s
    | cons j v =>
      rw [pack,pack] at e
      have t := congrArg (fun z => z%n) e
      dsimp only at t
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at t
      have g := Fin.ext t
      subst j
      rw [List.length_cons,List.length_cons] at s
      rw [ih (Nat.succ.inj s) (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e))]

def scan (u : Word) (i : Fin n) := u.foldl a i
def tag (u : Word) := pack (List.ofFn (scan a u))

theorem same {u v : Word} : tag a u=tag a v ↔ scan a u=scan a v := by
  rw [tag,tag]
  constructor
  · intro e
    have h := unique (by rw [List.length_ofFn,List.length_ofFn]) e
    funext i
    have f := congrArg (fun w : List (Fin n) => w[i.val]?) h
    simpa using f
  intro e
  rw [e]

def summary : Digest where
  value := tag a
  bound := n^n
  small u := by simpa only [List.length_ofFn,tag] using bounded (List.ofFn (scan a u))
  concat := by
    intro u v w z e f
    rw [same] at e f ⊢
    funext i
    simp only [scan,List.foldl_append]
    exact (congrArg (scan a w) (congrFun e i)).trans (congrFun f _)

end Automaton
end Rule30.TrackBeacon.Residue
