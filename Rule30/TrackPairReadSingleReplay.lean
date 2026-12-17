import Rule30.TrackPairReadSingleClock

/-! The raw window from T−4 through F+3 can be generated from the
corresponding suffix at age P·d+1. At d=0 the last three backward steps
are taken from the raw header, with a blank eastern tail. -/
namespace Rule30.TrackPairRead.Single.Replay
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open TrackFlag.Walk (date valid plan equation exponent snapshot)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {w : Word} {e d : Nat}

def agrees (p : CTS.Program) (w : Word) (e d : Nat) :=
  body w+1+delay (plan p e) (written p (plan p e))=height (plan p e).length+d

theorem resetRow (g : valid p e) (a : agrees p w e d) :
    Shift.same (frame ((Queue.code p).row w) (date p e))
      (frame (panel p).e.seed ((panel p).P*d+1)) (ray p e-3) := by
  intro i l
  have h := equation g w
  have b : TrackFlag.Walk.index p w e=d+2^(exponent e)*3 := by
    unfold TrackFlag.Walk.cycle at h
    unfold agrees at a
    omega
  have k := Serial.deep (panel p) (exponent e)
  have r : (panel p).source=(-2:Int) := rfl
  have z : (panel p).tap (exponent e)<i := by
    have := big g
    have := small p e
    unfold exponent at k ⊢
    unfold ray depth span at l
    omega
  rw [snapshot,b,(panel p).periodic d _ _ i z,(panel p).fromSeed]

theorem earlier (g : valid p e) (a : agrees p w e d)
    {y : Row} (b : ∀i,Queue.stop p<i → y i=false)
    (c : Shift.same (frame y 4) (frame (panel p).e.seed ((panel p).P*d+1)) (ray p e-3)) :
    Shift.same (frame ((Queue.code p).row w) (date p e-4)) y (ray p e-3) := by
  have h := room p e
  apply Shift.undo (k:=4) _ b
  · rw [←Ruler.add,Nat.sub_add_cancel (by omega : 4≤date p e)]
    intro i l
    exact (resetRow g a i l).trans (c i l).symm
  rw [Queue.encoded]
  exact (Pulse.dark (j:=Queue.stop p) (fun i l => Queue.outside p w i (.inr l)) _).2

theorem full {y : Row}
    (h : Shift.same (frame ((Queue.code p).row w) (date p e-4)) y (ray p e-3))
    (j : Nat) (b : j≤span p e+7) :
    let t := date p e-4+j
    sample p ((Queue.code p).row w) t=frame y j (address p t-↑t) := by
  let t := date p e-4+j
  have f : ray p e-3≤address p t-↑t := by
    have z := room p e
    rw [addressCorrect,path,level,during (e:=e) (by unfold t;omega)
      (by unfold t finish;omega)]
    unfold ray amount finish t
    split <;> omega
  have r := Shift.forward h j _ f
  rw [←Ruler.add,frame,show address p t-↑t+↑(date p e-4+j)=address p t by unfold t;omega] at r
  exact r

theorem complete (g : valid p e) (a : agrees p w e d)
    {y : Row} (b : ∀i,Queue.stop p<i → y i=false)
    (c : Shift.same (frame y 4) (frame (panel p).e.seed ((panel p).P*d+1)) (ray p e-3))
    (j : Nat) (l : j≤span p e+7) :
    let t := date p e-4+j
    sample p ((Queue.code p).row w) t=frame y j (address p t-↑t) :=
  full (earlier g a b c) j l

end Rule30.TrackPairRead.Single.Replay
