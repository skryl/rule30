import Rule30.BobbinLogicDigitsWord

/-! Conditional copies give nonnegative affine expressions on arbitrary
unbounded place registers. The coefficient is chosen by the queue head.
There is no trace-dependent schedule. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
open Reel (ticks)
set_option Elab.async false

/-- A phase-neutral way to erase one copy of the place register. -/
def discard : Tape := 4 :: Scale.erase

theorem clear_one : Sends discard [0] discard [] := by
  have a : Sends [4] [0] [4] [4] := by apply Reel.sound; decide
  exact a.thenRun Scale.eraseOne

theorem clear_all (n : Nat) : Sends discard (ticks 0 n) discard [] := by
  induction n with
  | zero => exact Sends.empty _
  | succ n ih => exact clear_one.join ih

def route (b : Bool) := if b then zeros 38 else discard

theorem route_ok (b : Bool) (n : Nat) :
    Sends (route b) (ticks 0 n) (route b) (ticks 0 (if b then n else 0)) := by
  cases b
  · exact clear_all n
  · exact held 38 n

/-- Send a complete new controller on each side of the register. -/
def gate (b : Digit → Bool) : Form :=
  .join (.join (select (fun p => translate (flat 38) (route (b p)))) (keep 36 .size))
    (select (fun p => translate (route (b p)) (flat 38)))

theorem gate_ok (w : Word) (b : Digit → Bool) :
    Sends (flat 74) (eval w (gate b)) (flat 74)
      (ticks 0 (if b (phase (first w)) then place w else 0)) := by
  let t := route (b (phase (first w)))
  have e : (flat 38).length = t.length := by
    have h : ∀ v : Bool, (flat 38).length = (route v).length := by decide
    exact h _
  have a := select_ok w (fun p => translate (flat 38) (route (b p)))
  have d := select_ok w (fun p => translate (route (b p)) (flat 38))
  have f := (a.join (keep_ok (f:=.size) (w:=w) (n:=place w) rfl 36)).join d
  have h := ((Drift.realizes _ _ [] e).join (route_ok _ (place w))).join
    (Drift.realizes _ _ [] e.symm)
  rw [List.nil_append,List.append_nil] at h
  exact f.thenRun h

def copies (c : Digit → Nat) : Nat → Form
  | 0 => .literal []
  | k+1 => .join (copies c k) (gate (fun p => decide (k < c p)))

theorem copies_ok (w : Word) (c : Digit → Nat) (k : Nat) :
    Sends (flat 74) (eval w (copies c k)) (flat 74)
      (ticks 0 (min k (c (phase (first w))) * place w)) := by
  induction k with
  | zero =>
    rw [Nat.zero_min,Nat.zero_mul]
    exact Sends.empty _
  | succ k ih =>
    have h := ih.join (gate_ok w (fun p => decide (k < c p)))
    rw [←Reel.ticks_add] at h
    by_cases p : k < c (phase (first w))
    · rw [if_pos (decide_eq_true p),Nat.min_eq_left (Nat.le_of_lt p)] at h
      rw [Nat.min_eq_left p,Nat.succ_mul]
      exact h
    rw [if_neg (by simp [p]),Nat.min_eq_right (by omega),Nat.add_zero] at h
    rw [Nat.min_eq_right (by omega)]
    exact h

def span (c : Digit → Nat) := c 0 + c 1 + c 2 + c 3 + c 4

theorem enough (c : Digit → Nat) (p : Digit) : c p ≤ span c := by
  have h : ∀ p : Digit, p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by decide
  unfold span
  rcases h p with rfl|rfl|rfl|rfl|rfl <;> omega

def affine (c d : Digit → Nat) : Form :=
  .join (copies c (span c)) (select (fun p => Drift.deposit 38 (ticks 0 (d p))))

theorem affine_ok (w : Word) (c d : Digit → Nat) :
    Sends (flat 74) (eval w (affine c d)) (flat 74)
      (ticks 0 (c (phase (first w)) * place w + d (phase (first w)))) := by
  have h := copies_ok w c (span c)
  rw [Nat.min_eq_right (enough ..)] at h
  have a := select_ok w (fun p => Drift.deposit 38 (ticks 0 (d p)))
  rw [Reel.ticks_add]
  exact h.join (a.thenRun (Drift.deposit_ok ..))

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
