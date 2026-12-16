import Rule30.WatchHeadCanalSoloWaitLaps

/-! A single changed input cell changes the ninth listening event.
Everything east of 512 cells is free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Packet (agree)

def start := 0xa6d4e4e1d97ea29f5d530128911bb8b6e042ff139c3f7ff2a9c7f2a
def control := start ^^^ (1 <<< 133)
def veto := roll start 16 ^^^ (1 <<< 92)

theorem first : laps start 8=true := by decide +kernel
theorem ninth : agree 114 (roll start 16) contact=true := by decide +kernel
theorem more : laps control 13=true := by decide +kernel
theorem still : (roll control 16).testBit 92=false := by decide +kernel
theorem held : clear control 37=true ∧ agree 32 (roll control 37) closed=true := by
  decide +kernel
theorem extended : laps veto 4=true := by decide +kernel
theorem stopped : clear veto 19=true ∧ agree 32 (roll veto 19) closed=true := by
  decide +kernel

variable {x y : Row} {j : Int}

theorem oneCell (h : Prefix x j 512 start) (g : Prefix y j 512 control)
    (i : Nat) (l : i<512) : x (j+↑i)≠y (j+↑i) ↔ i=133 := by
  rw [←h.packet i l,←g.packet i l]
  exact (show ∀t : Fin 512,start.testBit t.val≠control.testBit t.val ↔
    t.val=133 by decide +kernel) ⟨i,l⟩

theorem arrived (h : Prefix x j 512 start) :
    Prefix (run x 176) (j+16) 320 (roll start 16) := by
  have e : clear start 16=true := by decide +kernel
  exact cone h (by decide) e 16 (by decide)

theorem pulse (h : Prefix x j 512 start) :
    Signal (run x 176) (j+16) := by
  have q := (arrived h).shorten (by decide) ninth
  exact (Packet.Has.split (n:=92) (m:=22) (a:=socket) (b:=key) q.packet).2

theorem received (h : Prefix x j 512 start) (l : 137≤j) :
    Returns x j 8 ∧ run x 176 (j+108)=true ∧
    Retry.Ready (run x 319) (j+29) true ∧ Alarm x := by
  have r := lapsOk h (by decide) first
  have a : Waiting (run x 176) (j+16) := r.2
  have b := pulse h
  have c := a.send b
  have d := b.high
  rw [←run_add,show j+16+13=j+29 by omega] at c
  rw [show j+16+92=j+108 by omega] at d
  exact ⟨r,d,c,Retry.later (a.report b (by omega))⟩

theorem quietControl (h : Prefix x j 512 control) (l : 137≤j) :
    Returns x j 13 ∧ run x 176 (j+108)=false ∧ Quiet x j ∧ ¬Alarm x := by
  have q := closedQuiet h l (by decide) held.1 held.2
  have a := (cone h (by decide) held.1 16 (by decide)).packet 92 (by decide)
  rw [show j+↑(16:Nat)+↑(92:Nat)=j+108 by omega] at a
  exact ⟨lapsOk h (by decide) more,a.symm.trans still,q,Armed.quiet q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
