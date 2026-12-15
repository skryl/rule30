import Rule30.CompassBellCrestTempoFieldCarryCarolAlarm

/-! One choice of four literal cells at an unbounded actual write time. The original orbit is recovered exactly when the prescribed bits are unchanged. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Chime (Input key pins assign splice trialRow)

def writeTime (j : Nat) := time j+170
def output (x : Row) (j : Nat) := run x (writeTime j)
def mark (x : Row) (j : Nat) := pins (distance j) (output x j)
def assigned (x : Row) (j : Nat) (w : Input) := assign (distance j) w (output x j)
def history (x : Row) (j : Nat) (w : Input) := splice x (writeTime j) (assigned x j w)

variable {j i : Nat} {x y : Row} {b : Int} {w : Input}

theorem written (x : Row) (j : Nat) (w : Input) :
    pins (distance j) (history x j w (writeTime j))=w := by
  rw [history,splice,if_neg (by omega),Nat.sub_self,run,assigned]
  simp only [assign,pins,Tower.trial,if_pos rfl,
    if_neg (by omega : Canal.site (distance j)+201≠Canal.site (distance j)+195),
    if_neg (by omega : Canal.site (distance j)+201≠Canal.site (distance j)+198),
    if_neg (by omega : Canal.site (distance j)+201≠Canal.site (distance j)+200),
    if_neg (by omega : Canal.site (distance j)+200≠Canal.site (distance j)+198),
    if_neg (by omega : Canal.site (distance j)+200≠Canal.site (distance j)+195),
    if_neg (by omega : Canal.site (distance j)+198≠Canal.site (distance j)+195)]
  rfl

theorem unchanged (x : Row) (j : Nat) (w : Input) (t : Nat) (l : t<writeTime j) :
    history x j w t=run x t := if_pos l

theorem others (x : Row) (j : Nat) (w : Input) (i : Int) (a : i≠place j+201)
    (b : i≠place j+200) (c : i≠place j+198) (d : i≠place j+195) :
    history x j w (writeTime j) i=output x j i := by
  rw [history,splice,if_neg (by omega),Nat.sub_self,run,assigned]
  simp [assign,Tower.trial,position,a,b,c,d]

theorem Band.mark (a : Band x j true) : mark x j=key := by
  have h := a.hot.move 170
  rw [←run_add] at h
  rw [Carol.mark,output,writeTime,pins,←h _ (by rw [position];omega),
    ←h _ (by rw [position];omega),←h _ (by rw [position];omega),←h _ (by rw [position];omega)]
  exact Canal.Chime.written _

theorem Band.identity (a : Band x j true) : assigned x j key=output x j := by
  rw [assigned,←a.mark,Carol.mark,pins,assign,Tower.identity,Tower.identity,
    Tower.identity,Tower.identity]

theorem Band.ordinary (a : Band x j true) : history x j key=run x := by
  funext t
  rw [history,splice,a.identity,output]
  split
  · rfl
  rw [←run_add,show writeTime j+(t-writeTime j)=t by omega]

theorem preserves (a : West x y b) (n : Nat) (w : Input) :
    West (assign n w x) (assign n w y) b := by
  intro i l
  simp only [assign,Tower.trial,a _ l]

theorem Band.post (a : Band x j true) (w : Input) :
    West (lay (place j) 170 (Canal.Chime.changed w)) (assigned x j w) (place j+1630) := by
  have h := preserves (a.hot.move 170) (distance j) w
  rw [←Canal.Chime.trialRow,Canal.Chime.physical,position,←run_add,
    show place j+1800-↑(170:Nat)=place j+1630 by omega] at h
  exact h

end Rule30.ForwardLoom.Carol
