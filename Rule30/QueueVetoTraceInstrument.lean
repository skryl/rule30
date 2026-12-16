import Rule30.QueueVetoTraceChain

/-! Insert the optional changes in a copy of the physical orbit.
They use one coordinate per gate, and no control by previous results.
With every switch off the whole log is the autonomous trajectory. -/
namespace Rule30.QueueVeto.Frontier.Trace
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Duet (change)

variable (w : Word) (b sel : Bool) (u : Edits)

def offset := (↑(beginAt w b):Int)-site fixed w b
def inputSite := offset w b+edge w.length
def initial := clean w b (beginAt w b)
def driven := cycle (change (initial w b) (inputSite w b) sel) (inputSite w b) u
def record (t : Nat) := if t<beginAt w b then clean w b t else
  driven w b sel u (t-beginAt w b)

theorem atTime (t : Nat) : record w b sel u (beginAt w b+t)=driven w b sel u t := by
  rw [record,if_neg (by omega),Nat.add_sub_cancel_left]

theorem autonomous (n : Nat) :
    record w b false (List.replicate n (false,false))=run (start fixed w b) := by
  funext t
  rw [record]
  split
  · rfl
  rw [driven,idle]
  change run (run (start fixed w b) (beginAt w b)) (t-beginAt w b)=_
  rw [←run_add,Nat.add_sub_of_le (by omega)]

theorem ordinary (t : Nat) (i : Int) (l : i<inputSite w b-↑t-5) :
    driven w b sel u t i=clean w b (beginAt w b+t) i := by
  rw [driven,clear _ _ _ _ _ l,clean,run_add]
  exact light_cone (fun k _ g => change.other _ _ _ (by omega))

theorem cropped (t : Nat) :
    East (driven w b sel u t) (ideal w b sel u t) (offset w b) (cut w.length+↑t) := by
  have a : East (initial w b) (train w b) (offset w b) (cut w.length) := by
    intro i l
    have z := staged fixed w b 0 i l
    rw [Nat.add_zero,Ruler.origin] at z
    rw [initial,clean,show offset w b+i=point fixed w b (beginAt w b) i by
        unfold offset point;omega,observe,z]
  exact (a.toggle _ sel).chain _ _ _

theorem far : target w b=offset w b+↑(ready w.length) ∧
    offset w b+↑(ready w.length)-↑(flight w.length)≤inputSite w b-↑(ready w.length)-5 := by
  have h := smallReady w.length
  have f : 0<edge w.length := by unfold edge;omega
  unfold target point offset base flight inputSite
  rw [twice]
  unfold offset
  omega

theorem synchronized (g : u.length=w.length) (t : Nat) :
    record w b sel u (base w b+t)=run (record w b sel u (base w b)) t := by
  have h (r : Nat) : driven w b sel u (9*w.length+r)=run (driven w b sel u (9*w.length)) r := by
    unfold driven
    rw [←g,onward]
  rw [base,Nat.add_assoc,atTime,atTime,ready,Nat.add_assoc,h,h,run_add]

end Rule30.QueueVeto.Frontier.Trace
