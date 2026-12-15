import Rule30.CompassBellCrestTempoFieldCarryTrillBand

/-! A four-cell test controls the moving observer. Five cells pick out each
pair start. The addressed first bit sets the second wait to one or three. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def moveBit (a : Nat → Bool) := a 0 && a 1 && !(a 2 || a 5)
def launchBit (a : Nat → Bool) :=
  (!(a 1 || a 3 || a 5 || a 6 || a 8)) ||
    (a 1 && a 3 && a 5 && (a 6 ^^ a 8))

def moveAt (x : Row) := moveBit (fun i => x (-↑i))
def launchAt (x : Row) := launchBit (fun i => x (-↑i))

variable {x : Row} {s : Bool} {t i : Nat}

set_option maxHeartbeats 4000000 in
theorem checked (s : Bool) : ∀t : Fin 30,
    moveBit (bitAt s t.val)=decide (t.val=27) ∧
    launchBit (bitAt s t.val)=decide (t.val=4 ∨ t.val=11 ∨ t.val=15) := by
  cases s <;> decide +kernel

theorem switches (h : Oak.Last x s) (k : Nat) (l : t<30) :
    moveAt (block x k t)=decide (t=27) ∧
    launchAt (block x k t)=decide (t=4 ∨ t=11 ∨ t=15) := by
  let r := sample x k t
  have e (i : Nat) (q : i≤30) : r i=bitAt s t i := read h k l q
  change moveBit r=_ ∧ launchBit r=_
  have a := checked s ⟨t,l⟩
  dsimp only [moveBit,launchBit] at a ⊢
  rwa [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),e 5 (by decide),e 6 (by decide),
    e 8 (by decide)]

def PairAt (x : Row) (k t : Nat) (a b : Bool) :=
  launchAt (block x k t)=true ∧ sample x k t 0=a ∧
    sample x k (t+delay a) (4-delay a)=b ∧
    sample x k (t+delay a) (10-delay a)=(a&&b)

def slot (i : Nat) := if i=0 then 4 else if i=1 then 11 else 15
def first (s : Bool) (i : Nat) := if i=0 then s else !s
def second (i : Nat) := decide (i=1)

theorem table (s : Bool) : ∀i : Fin 3,
    let t := slot i.val
    let a := first s i.val
    let b := second i.val
    bitAt s t 0=a ∧ bitAt s (t+delay a) (4-delay a)=b ∧
      bitAt s (t+delay a) (10-delay a)=(a&&b) := by
  cases s <;> decide +kernel

theorem pairs (h : Oak.Last x s) (k : Nat) (l : i<3) :
    PairAt x k (slot i) (first s i) (second i) := by
  have d := Carry.date (first s i)
  have u : slot i=4 ∨ slot i=11 ∨ slot i=15 := by unfold slot;split <;> first | omega | (split <;> omega)
  rw [PairAt,(switches h k (by omega)).2,decide_eq_true_eq,and_iff_right u,
    read h _ (by omega) (by decide),read h _ (by omega) (by omega),
    read h _ (by omega) (by omega)]
  exact table s ⟨i,l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
