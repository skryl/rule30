import Rule30.MovingReelDrainGate

/-! Read every command and both inputs from the actual moving clock. -/
namespace Rule30.MovingReel
namespace Drain
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Fast (Clock Top)
open Watched.Control.Motion.Vault hiding frame
open Ruler (frame)

open Queue.Flare.Resend.Drain (source time active running)
open Queue.Binary (age parse Move)
variable (b : Bool)

def gauge : Clock where
  x := line b
  d := start+↑(207:Nat)
  P := 1
  E := age 0 (Resend.Drain.input b)
  H := (board b).returns (k:=207) (by cases b <;> decide +kernel)
  B j := (start+↑(207:Nat)-inspect (Queue.Flare.site 0) (2^j)).toNat
  L j := by
    have a := interior (Queue.Flare.site 0) (2^j)
    have g : Queue.Flare.site 0≤start+↑(207:Nat) := by decide
    rw [Nat.one_mul,show start+↑(207:Nat)-↑(start+↑(207:Nat)-
      inspect (Queue.Flare.site 0) (2^j)).toNat=inspect (Queue.Flare.site 0) (2^j) by omega]
    exact (lower b).changed _

theorem loaded : Queue.Binary.Loaded (gauge b) Resend.Drain.program := by
  have h : (List.ofFn fun i : Fin (Queue.Fast.raw Resend.Drain.program).length =>
      (bits b).testBit (207+i.val))=Queue.Fast.raw Resend.Drain.program := by cases b <;> decide +kernel
  apply Eq.trans _ h
  change (List.ofFn fun i : Fin (Queue.Fast.raw Resend.Drain.program).length =>
    line b (start+↑(207:Nat)+↑i.val))=_
  congr 1
  funext i
  rw [show start+↑(207:Nat)+↑i.val=start+↑(207+i.val:Nat) by omega,board b (207+i.val)]

theorem tap1 : (gauge b).tap 1=start+204 :=
  (gauge b).locate ((board b).higher 204) 1 (by
    rw [show (gauge b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap2 : (gauge b).tap 2=start+203 :=
  (gauge b).locate ((board b).higher 203) 2 (by
    rw [show (gauge b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap3 : (gauge b).tap 3=start+201 :=
  (gauge b).locate ((board b).higher 201) 3 (by
    rw [show (gauge b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap4 : (gauge b).tap 4=start+200 :=
  (gauge b).locate ((board b).higher 200) 4 (by
    rw [show (gauge b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap5 : (gauge b).tap 5=start+198 :=
  (gauge b).locate ((board b).higher 198) 5 (by
    rw [show (gauge b).P=1 from rfl];cases b <;> decide +kernel)

theorem literal :
    let c := gauge b
    [c.x (c.tap 1),c.x (c.tap 2),c.x (c.tap 3)]=Resend.Drain.input b := by
  dsimp only
  rw [tap1,tap2,tap3]
  change [line b (start+↑(204:Nat)),line b (start+↑(203:Nat)),
    line b (start+↑(201:Nat))]=_
  rw [board b 204,board b 203,board b 201]
  cases b <;> decide


theorem physical (t : Nat) (i : Int) :
    (gauge b).row t i=run (line b) t (i+↑t) := by
  change frame (line b) (1*t) i=_
  rw [Nat.one_mul];rfl

set_option maxHeartbeats 1500000 in
theorem moves (k : Nat) (l : active b k) :
    let q := gauge b
    let s := source b k
    Queue.Binary.State q s (time b k) ∧
    parse q 3 (q.row (time b k)) k s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,Move q [2,1] (q.row (time b k)) d ↔ d=t) ∧
      time b k+t=time b (k+1) ∧ Queue.Binary.State q (CTS.next s) (time b (k+1)) := by
  obtain ⟨v,r,t,u,d,e,g⟩ := Queue.Binary.move (loaded b) rfl (running l)
  rw [e] at g
  exact ⟨v,r,t,u,d,e,g⟩

end Drain
end Rule30.MovingReel
