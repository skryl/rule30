import Rule30.CyclicScanHornRepairTimeline

/-! The seven instructions are a function of the input length parameter alone. Register values, the edit and all emitted words are absent from the western program. Here.next includes physical recovery and the new read. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

def command (q r : Key) : Nat → Op
  | 0 => op 0
  | 1 => op 24
  | 2 => op 23
  | 3 => op 26
  | 4 => op 16
  | 5 => op (link q r).1
  | _ => op (link q r).2

def script (p : Nat) : Feed := fun n => command (key p (n/7)) (key p (n/7+1)) (n%7)
def initialPhase (b : Bool) := before boot (standard b)
def board (p : Nat) (b : Bool) := place (supply (script p) 0) (initialPhase b)
def Ready (x : Row) (p : Nat) (b : Bool) := Aligned x (script p) 0 (initialPhase b)
def raw (x : Row) (p : Nat) (s : Test) (k : Nat) := orbit (stage x p s (7*k)) 3

theorem initial (p : Nat) (b : Bool) : Ready (board p b) p b := Home.Nine.initial _ _ _

theorem lookup (p k d : Nat) (h : d<7) :
    script p (7*k+d)=command (key p k) (key p (k+1)) d := by
  rw [script,show (7*k+d)/7=k by omega,show (7*k+d)%7=d by omega]

theorem output (p k : Nat) (s : Test) :
    state (script p) (7*k) (arriving p s k) 3=writing p s k := by
  rw [state,state,state,state,lookup _ _ _ (by decide),lookup _ _ _ (by decide),
    lookup _ _ _ (by decide)]
  exact generated _ _

theorem finish (p k : Nat) (s : Test) :
    state (script p) (7*k+4) (leaving p s k) 3=arriving p s (k+1) := by
  rw [state,state,state,state,show 7*k+4+0=7*k+4 from rfl,
    show 7*k+4+1=7*k+5 from rfl,show 7*k+4+2=7*k+6 from rfl,
    lookup _ _ _ (by decide),lookup _ _ _ (by decide),lookup _ _ _ (by decide)]
  exact (crossing p k s).1

variable {x : Row} {p : Nat} {s : Test} {k : Nat}

def Here (x : Row) (p : Nat) (s : Test) (k : Nat) :=
  Aligned (stage x p s (7*k)) (script p) (7*k) (arriving p s k)

theorem Here.packet (g : Here x p s k) :
    Held (raw x p s k) (turn (op 26) (supply (script p) (7*k+4))) (writing p s k) := by
  have h := (Aligned.after g 3).ready
  rw [lookup _ _ _ (by decide),output] at h
  exact h

theorem Here.fly (g : Here x p s k) :
    Flying (stage x p s (7*k+3)) (supply (script p) (7*k+4)) (op 26) (passing p s k) := by
  rw [post,passing]
  have a := g.packet
  cases s with
  | clean b => exact flying a
  | patch e =>
    rw [actOn,altered]
    by_cases h : k=atPop p e
    · subst k
      rw [if_pos rfl,if_pos rfl]
      have v := cuts p e
      rw [writing,v.1,v.2.2] at a
      exact recover e a
    rw [if_neg h,if_neg h]
    exact flying a

theorem Here.left (g : Here x p s k) :
    Aligned (stage x p s (7*k+4)) (script p) (7*k+4) (leaving p s k) := by
  rw [resumed]
  exact g.fly.returned

theorem Here.next (g : Here x p s k) : Here x p s (k+1) := by
  have h := g.left.after 3
  rw [←exit x p s k 3 (by decide),finish] at h
  rw [show 7*k+4+3=7*(k+1) by omega] at h
  exact h

theorem here (g : Ready x p (sourceBit s)) (k : Nat) : Here x p s k := by
  induction k with
  | zero =>
    rw [Here,begins,arriving,show key p 0=boot from rfl]
    rcases s with b|(_|r)
    · exact g
    · rw [mode,if_neg (by omega)]
      exact g
    exact g
  | succ k ih => exact ih.next

end Rule30.CyclicScan.HornRepair
