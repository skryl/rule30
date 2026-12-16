import Rule30.CompassQueueFlareDriftCrossLastSource

/-! After both raw letters are gone, a common command presents the singleton XNOR as the entire remaining tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}

def last (n : Nat) := 39+10*n
def late (a b : Bool) := 12-3*a.toNat-b.toNat
def endgame (a b : Bool) := cfg (highBit a b) (tail b ++ emitted a b)
def single (b : Bool) := Scan.high [b]

theorem foldedSize (n : Nat) (a : Bool) :
    (stem a ++ zeros (2*n)).length=a.toNat+2+2*n := by
  rw [List.length_append,stem,List.length_append,zeroSize,zeroSize]
  rfl

theorem consumeStart (n : Nat) (a b : Bool) :
    Transit (cfg (!b) (folded n a b)) (a.toNat+2+2*n) (endgame a b) := by
  have z := ((thirdStart a b).thenPass (removeEven (highBit a b) n)) (tail b)
  rw [foldedSize,List.append_nil] at z
  exact z

theorem absorbing (h : CTS.halted d) (k : Nat) : stepN d k=d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stepN,Duet.advance,←stepN,ih,CTS.next,show d.tape=[] from h]

theorem progress (e : stepN d k=f) (l : ¬CTS.halted f) : Transit d k f := by
  refine ⟨e,?_⟩
  intro i u h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt u)
  rw [splitAt,absorbing h] at e
  exact l (e ▸ h)

theorem finite (a b : Bool) :
    Transit (endgame a b) (late a b) (single (highBit a b)) := by
  apply progress
  · cases a <;> cases b <;> rfl
  intro h;cases h

theorem generated (n : Nat) (a b : Bool) :
    Transit (Scan.low (tape n a b)) (last n) (single (highBit a b)) := by
  have z := (((first n a b).done.trans (second n a b).done).trans
    (consumeStart n a b)).trans (finite a b)
  rw [length,secondSize,show 12+4*n+(13+2*a.toNat+4*n+b.toNat)+(a.toNat+2+2*n)+
    late a b=last n by unfold late last;cases a <;> cases b <;> simp <;> omega] at z
  exact z

theorem bitAt (n : Nat) (a b : Bool) :
    Scan.source (tape n a b) (last n)=single (highBit a b) := (generated n a b).1

theorem lastStep (b : Bool) :
    Transit (single b) 1 (Scan.low (if b then pair01 else [])) := by
  constructor
  · cases b
    · exact Scan.high_zero _
    exact Scan.high_one []
  intro j l
  rw [show j=0 by omega];intro h;cases h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
