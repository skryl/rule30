import Rule30.DoubleRelayBobbinTrackHeddleFeedInstall
import Rule30.DoubleRelayBobbinTrackPostDovetail

/-! A selected appended command arrives at the chosen gate input. All commands of the same infinite source have physical witnesses, including the earlier high that wrote this particular bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

variable (p : CTS.Program) (w : Word) (i : Nat) (s : Plug)

def time (j : Nat) := Reader.tick (clock p w i s) p w j
def pin (j : Nat) := Reader.pin (clock p w i s) p w j-shift p w i s

variable {p w} (h : Reader.Live p w)
include h

theorem commands (j : Nat) :
    run (row p w i s) (time p w i s j) (pin p w i s j)=heads p w j := by
  rw [time,pin,←physical]
  exact Reader.read (clock p w i s) h j

theorem ordered {j k : Nat} (a : j<k) :
    time p w i s j<time p w i s k ∧ pin p w i s j<pin p w i s k := by
  have r := Reader.ordered (clock p w i s) h a
  unfold time pin
  omega

theorem placed :
    time p w i s i=date p w i ∧ pin p w i s i=port s := by
  obtain ⟨a,b⟩ := Reader.stable (original p w) h (z:=clock p w i s) rfl rfl i (keeps p w i s)
  refine ⟨a.symm,?_⟩
  rw [pin,←b,shift]
  omega

theorem delivered :
    run (row p w i s) (date p w i) (port s)=heads p w i := by
  have q := commands i s h i
  rwa [(placed i s h).1,(placed i s h).2] at q

theorem generated (l : w.length≤i) :
    ∃j<i,Dovetail.written p w i j (run (row p w i s) (date p w i) (port s)) ∧
      time p w i s j<date p w i ∧ pin p w i s j<port s ∧
      run (row p w i s) (time p w i s j) (pin p w i s j)=true := by
  obtain ⟨j,a,g⟩ := Dovetail.produced h l
  have q := ordered i s h a
  rw [(placed i s h).1,(placed i s h).2] at q
  exact ⟨j,a,by rw [delivered i s h];exact g,q.1,q.2,(commands i s h j).trans g.1⟩

theorem next {j : Nat} (a : i<j) :
    date p w i<time p w i s j ∧ port s<pin p w i s j ∧
      run (row p w i s) (time p w i s j) (pin p w i s j)=heads p w j := by
  have q := ordered i s h a
  rw [(placed i s h).1,(placed i s h).2] at q
  exact ⟨q.1,q.2,commands i s h j⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
