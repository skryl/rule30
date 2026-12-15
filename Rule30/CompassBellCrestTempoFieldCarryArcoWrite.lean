import Rule30.CompassBellCrestTempoFieldCarryArco

/-! The second read is at the same site one tick later. A flip after the first read leaves the second bit unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


def mid (x : Row) (e : Bool) := run (Duo.mark x 0 e) 1
def post (x : Row) (e f : Bool) := Duo.mark (mid x e) 0 f
def trace (x : Row) (e f : Bool) : Nat → Row
  | 0 => x
  | 1 => mid x e
  | t+2 => run (post x e f) (t+1)

def line (e f : Bool) : Choral.Line :=
  ⟨71,if e then (if f then 0x292ae6a71b3c597433 else 0x29aae6a71b3c597433)
      else if f then 0x286ae6a71b3c597433 else 0x28eae6a71b3c597433,false⟩

variable {x : Row} {s e f : Bool} {i : Int} {t : Nat}

theorem midEq (h : Shape x false) (e : Bool) (l : i≤7) :
    mid x e i=mid (Trill.head false) e i := by
  apply light_cone
  intro j _ u
  exact Trill.sameMark (h _ (by change j≤8;omega)) _ _

theorem operands (h : Shape x false) (e : Bool) :
    x 0=true ∧ mid x e 0=true ∧ mid x e (-2)=true := by
  rw [h _ (by decide),midEq h e (by decide),midEq h e (by decide)]
  cases e <;> decide

set_option maxHeartbeats 3000000 in
theorem table (e f : Bool) : ∀j : Fin 71,
    post (Trill.head false) e f (-63+↑j.val)=(line e f).bits.testBit j.val := by
  cases e <;> cases f <;> decide +kernel

theorem strip (h : Shape x false) (e f : Bool) : Has (post x e f) (-63) (line e f) := by
  constructor
  · intro j l
    change j<71 at l
    rw [←show post (Trill.head false) e f (-63+↑j)=(line e f).bits.testBit j from table e f ⟨j,l⟩]
    exact Trill.sameMark (midEq h e (by omega)) _ _
  simp [line]

theorem width (e f : Bool) : ∀j : Fin 10,65-j.val<(sweep (line e f) j.val).size := by
  cases e <;> cases f <;> decide +kernel

theorem steps (h : Shape x false) (e f : Bool) (l : t≤9) :
    Has (run (post x e f) t) (-63+↑t) (sweep (line e f) t) := by
  induction t with
  | zero => simpa using strip h e f
  | succ t ih =>
    have b : 65-t<(sweep (line e f) t).size := width e f ⟨t,by omega⟩
    rw [show (-63:Int)+↑(t+1:Nat)= -63+↑t+1 by omega,run,Choral.sweep]
    exact (ih (by omega)).next (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
