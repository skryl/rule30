import Rule30.CompassQueueStationWrite

/-!
The same moving ray sees the terminal, clears, rises again and
returns to zero at capture on the branch with a generated one.
The control side is identical on the two boards at that tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station.Choice
open Watched (alarm)

def stage (a b r m : Nat) := 2^(k a b r)*m-launch 0 (tape a b true)
def meeting (a b r : Nat) (v : Bool) := run (placed a b r v) (capture a b r)
def location (a b r : Nat) := start (capture a b r)+↑(capture a b r)

theorem atStage (a b r : Nat) {m : Nat} (l : 0<m) :
    sample a b r true (stage a b r m)=decide (m%2=1) := by
  have g : launch 0 (tape a b true)≤2^(k a b r)*m :=
    Nat.le_trans (bound a b r true) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by unfold k;omega)) (Nat.le_mul_of_pos_right _ l))
  rw [level,stage,Nat.add_sub_of_le g,q.active]

theorem order (a b r : Nat) :
    0<stage a b r 1 ∧ stage a b r 1<stage a b r 2 ∧
    stage a b r 2<stage a b r 3 ∧ stage a b r 3<date a b r := by
  have h := bound a b r true
  have e : 2^(k a b r)=2^(slot a b r)*4 := by rw [k,Nat.pow_add]
  have lo := (rising q (room a b r)).1
  have := Nat.two_pow_pos (d a)
  have := Nat.two_pow_pos (slot a b r)
  unfold stage date target
  omega

theorem reread (a b r : Nat) :
    sample a b r true (stage a b r 1)=true ∧
    sample a b r true (stage a b r 2)=false ∧
    sample a b r true (stage a b r 3)=true ∧
    sample a b r true (date a b r)=false ∧ sample a b r false (date a b r)=true :=
  ⟨atStage _ _ _ (by decide),atStage _ _ _ (by decide),atStage _ _ _ (by decide),
    reads _ _ _ true,reads _ _ _ false⟩

theorem same (a b r : Nat) (i : Int) (h : i<location a b r) :
    meeting a b r true i=meeting a b r false i := neutral _ _ _ _ h

theorem opposite (a b r : Nat) :
    meeting a b r true (location a b r)=false ∧
    meeting a b r false (location a b r)=true := ⟨reads _ _ _ true,reads _ _ _ false⟩

theorem remaining (a b r : Nat) (v : Bool) :
    alarm.eventually (meeting a b r v) ↔ meeting a b r v (location a b r)=true :=
  forward _ _ (even a b r)

theorem singleCell (a b r : Nat) (v : Bool) :
    let x := meeting a b r v
    ∃ y : Row, (∀ i, y i=if i=location a b r then !(x i) else x i) ∧
      (alarm.eventually y ↔ ¬alarm.eventually x) := by
  let n := capture a b r
  let z := suffix repeatOne (tape a b v) (q.tap (k a b r))
  exact ⟨_,change n z,causal n z (even a b r)⟩

theorem long (a b r : Nat) :
    r<capture a b r ∧ capture a b r<due (capture a b r) := by
  refine ⟨?_,late _⟩
  have := (before a b r).1
  have h := Nat.lt_two_pow_self (n:=k a b r)
  rw [capture,period]
  have g : r<k a b r := by unfold k slot;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Station.Choice
