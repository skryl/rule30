import Rule30.CompassQueueStationRead

/-!
One bit-string encoder for the delayed family. The three unary
fields specify the zeros on each side and the generation number.
The selected bit is the remaining literal. Both periods are fixed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station.Choice
open Pulse (Word)
open CTS (initial next halted)
open Watched (alarm)
open Watched.Control.Motion.Vault hiding initial

def field (a : Nat) (w : Word) := zeros a ++ true::w

def split : Word → Nat × Word
  | [] => (0,[])
  | true::w => (0,w)
  | false::w => ((split w).1+1,(split w).2)

theorem back (a : Nat) (w : Word) : split (field a w)=(a,w) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show field (a+1) w=false::field a w by rw [field,zeros,List.replicate_succ];rfl,
      split,ih]

structure Request where
  left : Nat
  right : Nat
  repeats : Nat
  value : Bool

def bits (a b r : Nat) (v : Bool) := field a (field b (field r [v]))

def decode (w : Word) : Request :=
  let x := split w
  let y := split x.2
  let z := split y.2
  ⟨x.1,y.1,z.1,z.2.head?.getD false⟩

theorem recover (a b r : Nat) (v : Bool) :
    decode (bits a b r v)=⟨a,b,r,v⟩ := by simp [decode,bits,back]

def board := host repeatOne
  (fun w => let h := decode w; tape h.left h.right h.value)
  (fun w => let h := decode w; q.tap (k h.left h.right h.repeats))
  (fun w => let h := decode w; capture h.left h.right h.repeats)

theorem encoded (a b r : Nat) (v : Bool) :
    board.row (bits a b r v)=placed a b r v := by
  rw [board,prepared]
  simp only [recover]
  rfl

theorem reports (a b r : Nat) (v : Bool) :
    Ray.Report (board.row (bits a b r v)) (due (capture a b r)) (!v) := by
  rw [encoded]
  exact sensor ..

theorem detects (a b r : Nat) (v : Bool) :
    alarm.eventually (board.row (bits a b r v)) ↔
    Halts next halted (initial repeatOne (tape a b v)) := by
  rw [encoded,exact]

theorem unbounded (a b bound : Nat) :
    ∃ r t, bound<r ∧ bound<t ∧ ∀ v,
      Ray.Report (board.row (bits a b r v)) t (!v) := by
  let r := bound+1
  have h := long a b r
  exact ⟨r,due (capture a b r),by unfold r;omega,by unfold r at *;omega,reports a b r⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Station.Choice
