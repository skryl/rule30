import Rule30.CompassBellCrestClimbNode

/-!
Carry the total and the chosen prefix together down the base-21
address. The initial phase, total projected rank and one root
key suffice, independent of all the remaining input details.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Pulse (Word)

abbrev State := Phase × Int
def step (z : State) : State := (lane z.1 z.2,scale z.1 z.2)

def runPath (b : State) (k : Key) : Nat → Nat → State × Key
  | 0,_ => (b,k)
  | 1,i => (b,digit b.1 id k (i%target.width))
  | d+2,i =>
    let (z,g) := runPath b k (d+1) (i/target.width)
    let p := step z
    (p,digit p.1 (scale z.1) g (i%target.width))

def single (w : Word) (d i : Nat) :=
  runPath (clock w 0) (root w (i/target.width^d)) d i

theorem track (w : Word) (d i : Nat) :
    single w d i=(clock w (d-1),path w d i) := by
  induction d generalizing i with
  | zero =>
    rw [single,Nat.pow_zero,Nat.div_one];rfl
  | succ d ih =>
    cases d with
    | zero => rw [single,Nat.pow_one];rfl
    | succ d =>
      specialize ih (i/target.width)
      rw [single, Nat.div_div_eq_div_mul,←Nat.pow_succ'] at ih
      rw [single,runPath,ih]
      rfl

def readSlot (w : Word) (d i : Nat) :=
  if (start w).val%7=0 ∨ d≤2 then strip (single w d i).2 else none

theorem readAt (w : Word) (d i : Nat) :
    (current w d).cells[i]?.getD none=readSlot w d i := by
  rw [cell,readSlot,slot,track]

theorem independent {w v : Word} {d i : Nat} (e : clock w 0=clock v 0)
    (b : root w (i/target.width^d)=root v (i/target.width^d)) :
    readSlot w d i=readSlot v d i := by
  have g : start w=start v := congrArg Prod.fst e
  rw [readSlot,readSlot,single,single,g,e,b]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
