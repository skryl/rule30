import Rule30.TransitSpan
import Rule30.TransitBalanced

/-!
A constructive balanced program for every admissible toggle.
The special case ignoring the last input implements any Boolean
function using one intervening cell. Its initial value is arbitrary.
-/
namespace Rule30.Controlled.Exact
open Arithmetic

abbrev Bank (n : Nat) := (f : Test) → Admissible n f → Balanced (gate n f)

def last (i : Nat) (c : Test) : Test := fun x => c x && !past (i+1) x
def middle (i : Nat) (c : Test) : Test := fun x => c x && !priorPast i x

def three (i : Nat) (c : Test) : Transform := fun x =>
  put (put (put x (i+2) (last i c x)) (i+1) (middle i c x)) i (c x)

variable {i : Nat} {c f : Test}

theorem middle_small (h : Small i c) : Small i (middle i c) :=
  h.both priorPast_small.neg

theorem last_small (h : Small i c) : Small (i+2) (last i c) :=
  (h.mono (by omega)).both (past_small (by omega)).neg

theorem through_three (i : Nat) (c : Test) (x : Tape) :
    root (gate i (c ∘ root) x) = three i c (root x) := by
  simp [gate,root_put,three,last,middle,past,priorPast]

theorem remove_two (h : Small i c) (x : Tape) :
    gate (i+1) (middle i c) (gate i c (three i c x)) = gate (i+2) (last i c) x := by
  simp only [gate,three,h.put_eq _ _ (show i ≤ i from Nat.le_refl _),
    h.put_eq _ _ (show i ≤ i+1 by omega),h.put_eq _ _ (show i ≤ i+2 by omega),
    (middle_small h).put_eq _ _ (show i ≤ i by omega),
    (middle_small h).put_eq _ _ (show i ≤ i+1 by omega),
    (middle_small h).put_eq _ _ (show i ≤ i+2 by omega),twice]

def transported (a : Bank i) (b : Bank (i+1)) (c : Test) (h : Admissible i c) :
    Balanced (gate (i+2) (last i c)) :=
  let u := (a (c ∘ root) (h.after base.lawful)).through (through_three i c)
  let v := b (middle i c) (no_last (middle_small h.small))
  ((u.thenDo (a c h)).thenDo v).as (remove_two h.small)

theorem last_diff (s : Small i c) (x : Tape) (b : Bool) :
    (last i c (put x (i+1) b) ^^ last i c x) = (c x && b) := by
  simp only [last,s.put_eq _ _ (show i ≤ i+1 by omega),past_put]
  cases c x <;> cases past (i+1) x <;> cases b <;> rfl

theorem last_delta (s : Small i c) : delta (i+1) (last i c) = c := by
  funext x
  rw [delta,flip_put,Bool.xor_comm,last_diff s,Bool.and_true]

def basis (a : Bank i) (b : Bank (i+1)) :
    Basis i (fun p => Balanced (gate (i+2) p)) where
  cast := Balanced.test
  add := Balanced.sum
  pair c g hc hg := (b g hg).difference (transported a b c hc) (by omega)
    (fun x => last_diff hc.small x (g x))

def extend (a : Bank i) (b : Bank (i+1)) : Bank (i+2) :=
  fun f h =>
    let c := delta (i+1) f
    have u : Admissible i c := h.2
    let z := transported a b c u
    have q : Small (i+1) (plus f (last i c)) :=
      lower h.small (last_small u.small) (last_delta u.small).symm
    let p := span i _ (basis a b) _ q
    (p.sum z).test (fun x => by simp [plus,Bool.xor_assoc])

def gateProgram : (n : Nat) → Bank n
  | 0 => first
  | 1 => second
  | n+2 => extend (gateProgram n) (gateProgram (n+1))

def compile (n : Nat) (f : Test) (s : Small n f) :=
  gateProgram (n+1) f (no_last s)

theorem computes (n : Nat) (f : Test) (s : Small n f) (m : Nat) (x : Tape) (j : Nat)
    (lt : j < m) :
    scan ((compile n f s).program.word m) x j =
      if j = n+1 then x j ^^ f x else x j :=
  (compile n f s).program.correct m x j lt

theorem balanced (n : Nat) (f : Test) (s : Small n f) (m : Nat) :
    2^m ∣ ((compile n f s).program.word m).length :=
  (compile n f s).duration m

end Rule30.Controlled.Exact
