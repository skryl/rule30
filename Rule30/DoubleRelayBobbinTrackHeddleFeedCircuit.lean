import Rule30.DoubleRelayBobbinTrackHeddleFeedSource

/-! The actual selected command controls one of two NOR outputs without any restriction on the neighboring cell. This circuit keeps operating for all later rounds, even after an intervention. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

variable (p : CTS.Program) (w : Word) (i : Nat)

variable (s : Plug)
def start := run (row p w i s) (date p w i)
def read (x : Row) := if x 3 then run x 2 2 else !run x 1 2

theorem sense {x : Row} (h : Ready x) : read x=x 2 := by
  rw [read,h.pair.1,h.pair.2.2]
  cases x 3 <;> simp

theorem always (n : Nat) : Ready (run (start p w i s) (11*n)) :=
  (ready p w i s).returning n

theorem gate (n : Nat) :
    run (row p w i s) (date p w i+11*(n+1)) 2=
      update (run (row p w i s) (date p w i+11*n) 2) (fresh (start p w i s) n) := by
  rw [run_add,run_add (row p w i s) (date p w i)]
  exact (ready p w i s).loop n

theorem announce (t : Nat) (b : Bool) :
    heard (start p w i s) t ∧ sample (start p w i s) (t+8)=b ↔
    ∃n,t=11*n+3 ∧ update (sample (start p w i s) (11*n)) (fresh (start p w i s) n)=b :=
  (ready p w i s).announce t b

theorem steer (n : Nat) (b : Bool) :
    let y := run (start p w i s) (11*n)
    let z := set y b
    read z=b ∧ (∀j: Int, j≠2 → z j=y j) ∧ ∀m,Ready (run z (11*m)) := by
  intro y z
  have h : Ready z := (always p w i s n).set _
  exact ⟨(sense h).trans (if_pos rfl),fun _ e => if_neg e,h.returning⟩

theorem turn (n : Nat) :
    let y := run (start p w i s) (11*n)
    let z := set y (!y 2)
    let d := if y 3 then 2 else 1
    Ready z ∧ run z d 2= !run y d 2 ∧ run z 1 3= !run y 1 3 :=
  (ready p w i s).effect n

theorem response (h : Reader.Live p w) :
    read (start p w i direct)=heads p w i ∧
    read (set (start p w i direct) (!(start p w i direct 2)))=(!heads p w i) := by
  have e : start p w i direct 2=heads p w i := delivered i direct h
  have f : Ready (start p w i direct) := ready p w i direct
  rw [sense f,sense (f.set _),set,if_pos rfl,e]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
