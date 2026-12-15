import Rule30.QuickStopTripletResult

/-! Staggered contacts at sites 31 and 30. The site-3 clock
selects the active site, the write enable and the next contact delay.
The bounded tape readout uses those three columns plus site 27. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word config)

def phase (c : Cfg) := decide (c.phase.val=1)
def offset (p : Bool) := if p then 8 else 3
def delayToNext (p : Bool) := if p then 17 else 27
def delayToTest (p : Bool) := if p then 24 else 29
def port (c : Cfg) (x : Row) := run x (offset (phase c))

-- All four observations have absolute, input-independent addresses.
def head (y : Row) := if y 3 then y 30 else y 31
def append (y : Row) := y 3 && y 30
def more (y : Row) := y 27
def next (y : Row) := run y (delayToNext (y 3))
def empty (y : Row) := run y (delayToTest (y 3)) 3

def codeword (stage extra : Bool) : Word :=
  (if stage then [true] else [false,true]) ++ if extra then [false,true] else []
def cyclicState (stage extra : Bool) := config stage (codeword stage extra)

-- Reconstruct a bounded tape from raw head readings, writes, and
-- the clock. The zero-depth base is a recurrent pair or the empty tape.
def read : Nat → Row → Word
  | 0,y => if empty y then [] else codeword (y 3) (more y)
  | n+1,y => if empty y then [] else
    let w := read n (next y)
    head y :: if append y then w.dropLast.dropLast else w
def tape (y : Row) := read 9 y

variable {x : Row} {c : Cfg} {z : Nat}

theorem stage (c : Cfg) (d : ¬CTS.halted c) :
    phase (CTS.next c)=(!phase c) := by
  unfold phase CTS.next
  cases h : c.tape with
  | nil => exact False.elim (d h)
  | cons b w =>
    have q : ∀ i : Fin 2,decide ((i.val+1)%2=1)=(!decide (i.val=1)) := by decide
    exact q c.phase

theorem pace (p : Primed x) (c : Cfg) : port c x 3=phase c := by
  have w : offset (phase c)<10 := by cases phase c <;> decide
  rw [port,p.armed.through (k:=0) (fun _ e => by omega) w]
  cases phase c <;> decide

theorem arrive (p : Primed x) (d : ¬CTS.halted c) :
    next (port c x)=port (CTS.next c) (run x 22) := by
  rw [next,pace p,port,port,stage c d,←run_add,←run_add]
  cases phase c <;> rfl

theorem test (p : Primed x) (c : Cfg) : empty (port c x)=run x 32 3 := by
  rw [empty,pace p,port,←run_add]
  cases phase c <;> rfl

theorem enabled (p : Primed x) (h : head (port c x)=c.tape.headD false) :
    append (port c x)=Triplet.writing c := by
  rw [Triplet.writing,←h,append,head,pace p]
  change (phase c && _)= (phase c && _)
  cases phase c <;> rfl

theorem forward_pin (p : Primed x) (v : Upper x 38 z) (t : Nat) (l : t≤8) :
    Upper (run x t) (38-t) (forward z t) := by
  induction t with
  | zero => exact v
  | succ t ih =>
    have q := ih (by omega)
    rw [show 38-t=38-(t+1)+1 by omega] at q
    have w := q.step
    rw [p.clock (by omega)] at w
    exact w

end Rule30.Quick.Stop.Free.Port.Cadence
