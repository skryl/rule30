import Rule30.CompassBellCrestScope
import Rule30.CompassBellCrestAligned

/-!
A comparison interval of 286 ticks per frame slot. Padded frames
grow by a constant factor, so every interval is determined by
the current source frame and the program. The encoder uses the
same geometric progression from the input length alone.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
open Pulse (Word)
open Plan (Target)
open Aligned (frame)

variable (p : Target)

def blocks : Nat → Nat
  | 0 => 0
  | d+1 => blocks d+p.width^d

def offset (w : Word) (d : Nat) := max 1 w.length * blocks p d
def span (w : Word) (d : Nat) := max 1 w.length * p.width^d
def ticks (s : p.Frame) := 286*max 1 s.cells.length

theorem origin (w : Word) : offset p w 0=0 := by rw [offset,blocks,Nat.mul_zero]

theorem more (w : Word) (d : Nat) : offset p w (d+1)=offset p w d+span p w d := by
  rw [offset,offset,span,blocks,Nat.mul_add]

theorem room (w : Word) (d : Nat) : max 1 w.length≤span p w d := by
  have h := p.expands
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem width (w : Word) (d : Nat) :
    (frame p (p.start w) d).cells.length=span p w d := by
  induction d with
  | zero =>
    change (Plan.pack (max 1 w.length) w).length=_
    rw [Plan.pack_length (Nat.le_max_right _ _),span,Nat.pow_zero,Nat.mul_one]
  | succ d ih =>
    rw [Aligned.more,Target.advance,Target.size,ih,span,span,Nat.pow_succ,
      Nat.mul_comm p.width,Nat.mul_assoc]

theorem period (w : Word) (d : Nat) :
    286*offset p w d + ticks p (frame p (p.start w) d)=286*offset p w (d+1) := by
  have := room p w d
  rw [more,ticks,width,Nat.max_eq_right (by omega),Nat.mul_add]

theorem positive (s : p.Frame) : 0<ticks p s := by unfold ticks;omega

theorem ordered (w : Word) {i j : Nat} (h : i<j) : offset p w i<offset p w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := room p w j
    rw [more]
    by_cases a : i=j
    · rw [a];omega
    have := ih (by omega)
    omega

theorem lower (w : Word) (d : Nat) : d≤offset p w d := by
  induction d with
  | zero => omega
  | succ d ih =>
    have := room p w d
    rw [more];omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
