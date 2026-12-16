import Rule30.CompassQueueFlareDriftCrossFoldSource

/-! After the final halving the last three triples place a single generated one behind a variable string of freshly written zeros. Its phase decides whether that one regenerates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Rule30.CyclicScan

def phase (w : Word) := CyclicScan.Duet.fold w false
def front : Word := [false,true,false,false,true]
def slots (w : Word) := zeros (weight w)
def panel : Word := [false,false,true]
def lone (b : Bool) := cfg b [true]

theorem unfoldThree (n : Nat) :
    Pass false (layer 0 n) true (front ++ zeros n) := by
  have one : Pass false [false,true,false] true [false,true] :=
    (rotate 1).thenPass (bitPass false false)
  exact ((half 1).thenPass one).thenPass (collapse n)

theorem peel : Pass true front false panel :=
  ((collapse 1).thenPass (bitPass true false)).thenPass (rotate 1)

theorem parts (u v : Word) : slots (u++v)=slots u++slots v := by
  simp only [slots,weight,List.count_append,zerosJoin]

theorem remove (a : Bool) (w : Word) :
    Pass a (slots w) (CyclicScan.Duet.fold w a) [] := by
  induction w generalizing a with
  | nil => exact emptyPass _
  | cons b w ih =>
    cases b
    · rw [slots,split,show false.toNat=0 by rfl,Nat.zero_add,CyclicScan.Duet.fold,Bool.xor_false]
      exact ih _
    rw [slots,split,show true.toNat=1 by rfl,Nat.add_comm,zeros,
      CyclicScan.Duet.fold,Bool.xor_true]
    exact (bitPass a false).thenPass (ih (!a))

theorem second (w : Word) : Pass true (front ++ slots w) (phase w) panel :=
  peel.thenPass (remove false w)

theorem tail (a : Bool) : Transit (cfg a panel) 2 (lone a) := by
  have g := removeEven a 1 [true]
  exact g

theorem phaseRun (w : Word) :
    Transit (Scan.low (layer 0 (weight w))) (16+3*weight w) (lone (phase w)) := by
  have f := ((unfoldThree (weight w)).done.trans (second w).done).trans (tail (phase w))
  rw [show (layer 0 (weight w)).length=9+2*weight w from stepSize 0 _,
    List.length_append,show front.length=5 by rfl,slots,zeroSize,
    show 9+2*weight w+(5+weight w)+2=16+3*weight w by omega] at f
  exact f

theorem finalMove (a : Bool) :
    Transit (lone a) 1 (if a then Scan.low (pairs 1) else Scan.high [false]) := by
  cases a
  · exact (bitPass false true).done
  exact (bitPass true true).done

theorem life : ∀ j, ¬CTS.halted (stepN (lone true) j) :=
  (finalMove true).always (fun j => ((Scan.forever 0).2 j).1)

theorem death : Transit (lone false) 2 (Scan.low []) :=
  (finalMove false).trans (bitPass true false).done

theorem decisive (a : Bool) : Halts CTS.next CTS.halted (lone a) ↔ a=false := by
  cases a
  · exact iff_of_true ⟨2,by rw [show iterateSource CTS.next (lone false) 2=Scan.low [] from death.1];rfl⟩ rfl
  exact iff_of_false (fun ⟨j,h⟩ => life j h) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
