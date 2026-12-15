import Rule30.CompassBellApertureSevenSpringCycle

namespace Rule30.Watched.Control.Seven.Edge.Spring
open FeedRail
open Twist (Command)
open Ripple (keep)

abbrev Controls := Nat → Bool

def expect (g : Command) (b : Bool) (v : Controls) : Nat → Bool
  | 0 => b
  | n+1 => Twist.next g (expect g b v n ^^ v n)

def block (s : Row) (v : Controls) : Nat → Row
  | 0 => s
  | n+1 => run (replace (v n) (run (block s v n) 28) (-1-150*n)) 532

variable {s : Row} {b : Bool} {g : Command}

theorem block_eq (s : Row) (n : Nat) :
    block s (fun _ => false) n=run s (560*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,replace,if_neg (by decide),ih,←run_add,←run_add,
      show 560*n+28+532=560*(n+1) by omega]

theorem translate (s : Row) (r : Nat) (e : Bool) (i : Int) :
    shift r (replace e s (i-r))=replace e (shift r s) i := by
  funext j
  cases e <;> simp [replace,shift,flip]

theorem Ready.all (h : Ready (drum g) b s) (v : Controls) (n : Nat) :
    Ready (drum g) (expect g b v n) (shift (150*n) (block s v n)) := by
  induction n with
  | zero => rw [Nat.mul_zero,shift_zero];exact h
  | succ n ih =>
    have t := ih.cycle (v n)
    rw [advance_eq,moved,←translate,moved (150*n),←shifts,
      show (↑(150*n:Nat):Int)=150*n by omega] at t
    rw [Nat.mul_succ,block,expect]
    exact t

def see (s : Row) (i : Int) (g : Command) (b : Bool) :=
  s (-8-i)=g.1 ∧ s (-2-i)=g.2 ∧ s (3-i)=b

theorem observe (v : Controls) (g : Command) (b : Bool) (n : Nat) :
    let s := block (initial g b) v n
    let c := expect g b v n
    let q := replace (v n) (run s 28) (-1-150*n)
    see s (150*n) keep c ∧ run s 28 (-1-150*n)=c ∧
      see (run q 252) (75+150*n) g (c ^^ v n) ∧
      run q 532 (3-(150+150*n))=Twist.next g (c ^^ v n) := by
  dsimp only
  have t := (start g b).all v n
  have a := t.first.fields
  have k := t.first.probe.1
  have m := (t.second (v n)).fields
  have y := (t.cycle (v n)).read
  rw [moved] at k
  rw [spend,moved,←translate,moved (150*n)] at m
  rw [advance_eq,moved,←translate,moved (150*n)] at y
  simp only [shift,Int.natCast_mul,Int.reduceNatCast,Int.sub_sub] at a k m y
  exact ⟨a,k,m,y⟩

end Rule30.Watched.Control.Seven.Edge.Spring
