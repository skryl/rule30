import Rule30.TwoReachMonitorSerial

/-!
For every tick inside a 39-tick slot the whole moving half-line
through relative site +5 is determined by the initial left input and
the eight packet cells. At slot boundaries it reaches through +7.
Single- and three-tick packet certificates protect the right edge.
-/
namespace Rule30.Two.Reach.Monitor.Front
open Feedback.Five
open Recurrent Packet Plan.Packed Stride
variable {x y z : Row} {s : State} {b : Bool}

def block (b : Bool) := if b then 0x1892959c838e10e else 0x892959c838e10e

private theorem lookup (b : Bool) (i : Fin 57) :
    (block b).testBit i.val=
      if -57+(i.val:Int)= -1 then b else Dwell.profile (-57+(i.val:Int)) := by
  decide +revert +kernel

theorem packed (h : Held x (slot b y) s) : Has x (-57) 57 (block b) := by
  intro i hi
  have g := lookup b ⟨i,hi⟩
  change (block b).testBit i=_ at g
  rw [g]
  dsimp only
  split
  next e => rw [e];exact (wire h.base).1.symm
  next e =>
    have f : slot false y (-57+i)=Dwell.profile (-57+i) :=
      (Dwell.fixed [false] y Dwell.profile _ (by simp;omega) (by omega)).trans
        (Dwell.hold 1 _ (by omega))
    cases b with
    | false => exact (h.base _ (by omega) |>.trans f).symm
    | true =>
      have r := (wire h.base).2 (-57+i) (by omega)
      rw [toggle,if_neg e] at r
      exact (r.trans f).symm

def boundary (j : Nat) : Int := 6-↑(6*j/13)

private def plan (j : Fin 39) := Stride.parse ([
  "","1","11","3","31","311","33","331","3311","333",
  "3133","31331","3333","33331","333113","33333","333133","3331331",
  "333333","3333331","33333311","3333333","33333313","333333131",
  "33333333","333333133","3333331313","333333333","3333331333","33333313133",
  "3333333333","33333313333","333333133331","33333333333","333333333331",
  "3333331333313","333333333333","3333333333331","33333313333133"][j.val]!)

private def size (j : Fin 39) := 63-j.val-6*j.val/13
private def initial (b : Bool) (s : State) := join 1 57 (block b) (packet s)

private theorem duration (j : Fin 39) : elapsed (plan j)=j.val := by decide +revert +kernel

set_option maxHeartbeats 10000000 in
private theorem valid (b : Bool) (s : State) (j : Fin 39) :
    checkSteps (evolve (initial b s) j.val) (size j) 65 (initial b s) (plan j)=true := by
  decide +revert +kernel

private theorem center (h : Has x (-57) 65 (initial b s)) (j : Fin 39) :
    Has (run x j.val) (-57+j.val) (size j) (evolve (initial b s) j.val) := by
  have f := Stride.sound h (valid b s j)
  rwa [duration] at f

theorem retained {w : Nat} (hw : 6≤w) (a : Nat) (e : ∀ i : Int, i<w → x i=z i)
    (u : ∀ k : Fin 39, Has (run x k.val) (-57+k.val)
      (57+w-k.val-6*k.val/13) (evolve a k.val))
    (v : ∀ k : Fin 39, Has (run z k.val) (-57+k.val)
      (57+w-k.val-6*k.val/13) (evolve a k.val))
    (j : Nat) (hj : j<39) (i : Int) (hi : i < ↑w-↑(6*j/13)) :
    run x j i=run z j i := by
  induction j generalizing i with
  | zero => exact e i (by omega)
  | succ j ih =>
    by_cases lo : -57+↑(j+1:Nat)≤i
    · let k := (i+57-↑(j+1:Nat)).toNat
      have l : k<57+w-(j+1)-6*(j+1)/13 := by unfold k;omega
      have g := (u ⟨j+1,hj⟩ k l).symm.trans (v ⟨j+1,hj⟩ k l)
      dsimp only at g
      rwa [show -57+↑(j+1:Nat)+(k:Int)=i by unfold k;omega] at g
    rw [run,run,Rule30.step,Rule30.step,ih (by omega) (i-1) (by omega),
      ih (by omega) i (by omega),ih (by omega) (i+1) (by omega)]

theorem forced (h : Held x (slot b y) s) (e : ∀ i : Int, i<8 → x i=z i)
    (j : Nat) (hj : j<39) (i : Int) (hi : i<boundary j) :
    run x j i=run z j i := by
  have u : Has x (-57) 65 (initial b s) := (packed h).append h.data
  have v : Has z (-57) 65 (initial b s) := fun k l => (u k l).trans (e _ (by omega))
  exact retained (w:=6) (by decide) (initial b s) (fun i l => e i (by omega))
    (center u) (center v) j hj i hi

end Rule30.Two.Reach.Monitor.Front
