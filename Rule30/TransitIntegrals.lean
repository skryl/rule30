import Rule30.TransitTable

/-!
Extract repeated temporal sums of an arbitrary cell directly from
the final action of a controlled strip. Each summation costs two
more cells and cancels the unknown evolution at the intermediate
site by running both initial values there.
-/
namespace Rule30.Transit.Integrals
open Arithmetic

def flip (x : Tape) (j : Nat) : Tape :=
  fun i => if i = j then !x i else x i

theorem before (x : Tape) (j : Nat) : Agree j x (flip x j) := by
  intro i hi
  simp [flip,Nat.ne_of_lt hi]

theorem changed (w : Word) (x : Tape) (j : Nat) :
    scan w (flip x j) j = !scan w x j := by
  have e := packet w x (flip x j) j (before x j)
  rw [show flip x j j = !x j by simp [flip]] at e
  exact (show ∀ a b c : Bool, (a ^^ b) = (c ^^ !c) → b = !a by decide) _ _ _ e

/-- XOR over both choices at i+1, i+3, ..., i+2r-1. -/
def cube (i : Nat) : Nat → (Tape → Bool) → Tape → Bool
  | 0, f, x => f x
  | r+1, f, x => cube i r (fun y => f y ^^ f (flip y (i+2*r+1))) x

theorem cube_xor (i r : Nat) (f g : Tape → Bool) (x : Tape) :
    cube i r (fun y => f y ^^ g y) x = (cube i r f x ^^ cube i r g x) := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [cube,cube,cube,← ih]
    apply congrArg (fun h => cube i r h x)
    funext y
    exact (show ∀ a b c d : Bool,
      ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem cube_zero (i r : Nat) (x : Tape) :
    cube i r (fun _ => false) x = false := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

def read (i r : Nat) (w : Word) (x : Tape) : Bool :=
  cube i r (fun y => !scan w y (i+2*r)) x

theorem read_zero (i : Nat) (w : Word) (x : Tape) : read i 0 w x = !scan w x i := by
  simp [read,cube]

theorem read_nil (i r : Nat) (x : Tape) : read i (r+1) [] x = false := by
  unfold read
  rw [cube]
  have eq : (fun y : Tape => !scan [] y (i+2*(r+1)) ^^
        !scan [] (flip y (i+2*r+1)) (i+2*(r+1))) = (fun _ => false) := by
    funext y
    change (!y _ ^^ !flip y _ _) = _
    simp [flip,show i+2*(r+1) ≠ i+2*r+1 by omega]
  rw [eq,cube_zero]

/-- At a single tick, comparing two experiments which differ
initially only at j+1 cancels that intermediate site. -/
theorem cancel_middle (i : Nat) (w : Word) (s : Signal) (x : Tape) :
    (!scan (w++[s]) x (i+2) ^^ !scan (w++[s]) (flip x (i+1)) (i+2)) =
      ((!scan w x (i+2) ^^ !scan w (flip x (i+1)) (i+2)) ^^ !scan w x i) := by
  rw [scan_append,scan_append]
  change (!(scan w x (i+2) ^^ (scan w x (i+1) || scan w x i)) ^^
    !(scan w (flip x (i+1)) (i+2) ^^
      (scan w (flip x (i+1)) (i+1) || scan w (flip x (i+1)) i))) = _
  rw [changed,← (packet w).preserve (before x (i+1)) i (by omega)]
  exact (show ∀ a b c d : Bool, (!(a ^^ (b || c)) ^^ !(d ^^ (!b || c))) =
    ((!a ^^ !d) ^^ !c) by decide) _ _ _ _

theorem read_tick (i r : Nat) (w : Word) (s : Signal) (x : Tape) :
    read i (r+1) (w++[s]) x = (read i (r+1) w x ^^ read i r w x) := by
  unfold read
  rw [cube,cube,← cube_xor]
  apply congrArg (fun h => cube i r h x)
  funext y
  rw [show i+2*(r+1)=i+2*r+2 by omega]
  exact cancel_middle _ _ _ _

theorem read_eq {i r m : Nat} {u v : Word} (h : Equivalent m u v) (lt : i+2*r < m)
    (x : Tape) : read i r u x = read i r v x := by
  unfold read
  apply congrArg (fun g => cube i r g x)
  funext y
  rw [h y _ lt]

def gap (i r : Nat) (u : Word) (x : Tape) (v : Word) (y : Tape) :=
  read i r u x ^^ read i r v y

theorem gap_tick (i r : Nat) (u : Word) (x : Tape) (v : Word) (y : Tape)
    (s t : Signal) :
    gap i (r+1) (u++[s]) x (v++[t]) y =
      (gap i (r+1) u x v y ^^ gap i r u x v y) := by
  unfold gap
  rw [read_tick,read_tick]
  exact (show ∀ a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem gap_start (i r : Nat) (x y : Tape) : gap i (r+1) [] x [] y = false := by
  simp [gap,read_nil]

theorem gap_zero (i : Nat) (u : Word) (x : Tape) (v : Word) (y : Tape) :
    gap i 0 u x v y = (scan u x i ^^ scan v y i) := by
  simp only [gap,read_zero]
  exact (show ∀ a b : Bool, (!a ^^ !b) = (a ^^ b) by decide) _ _

theorem gap_same {i r m : Nat} {u v : Word} (h : Equivalent m u v) (lt : i+2*r < m)
    (x : Tape) : gap i r u x v x = false := by
  simp only [gap,read_eq h lt,Bool.xor_self]

end Rule30.Transit.Integrals
