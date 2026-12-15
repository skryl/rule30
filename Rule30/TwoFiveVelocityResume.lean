import Rule30.TwoFiveVelocitySignal

/-! A single finite tape restarts any prescribed finite continuation
after a variable number of passes. The elapsed time is allowed to
change but the position of the returned ray is fixed. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape.Direction (prepared)
open Routing.Op (Pins)
open Ruler (frame)

def sample (inv : Bool) : Row := fun j => (code inv true).testBit (j-182).toNat
def pre (inv : Bool) (y : Row) := FromRay.install (sample inv) 182 14 y
def rewind (inv : Bool) (y : Row) :=
  FromRay.install (prepared false true true) 184 5910 (shift (pre inv y) 184)
def receiver (inv : Bool) (y : Row) :=
  seat false true true (rewind inv y)
def resume (x : Row) (n : Nat) := shift (frame (strike x n) 14) 182
def latency (n : Nat) := 6604+129280*n

variable {x y : Row} {inv : Bool} {w n : Nat}

theorem pre.contact (inv : Bool) (y : Row) : Contact (pre inv y) inv true := by
  refine ⟨?_,?_,fun h => by contradiction⟩
  · intro i hi
    have tab (u : Bool) (k : Fin 21) : (fixed u).testBit k.val=(code u true).testBit k.val :=
      by decide +revert +kernel
    rw [pre,FromRay.high _ _ _ _ _ (by omega),sample,show ((182:Int)+i-182).toNat=i by omega]
    exact tab inv ⟨i,hi⟩
  rw [pre,FromRay.high _ _ _ _ _ (by omega),sample]
  cases inv <;> decide

theorem resume.actual (x : Row) (n : Nat) : resume x n=Guarded.after x (latency n) 7569 := by
  funext i
  rw [resume,strike,inlet,←Ruler.add,←Ruler.add,Rotor.Front.move,shift,shift,
    Guarded.after,shift,show i+182+ -7751=i+ -↑(7569:Nat) by omega,
    show 680+(129280*n+5910+14)=latency n by unfold latency;omega]

theorem resume.site (x : Row) (n : Nat) (j : Int) :
    resume x n j=run x (latency n) (j-965+129280*n) := by
  rw [resume.actual,Guarded.after,shift,frame]
  congr 1
  unfold latency
  omega

theorem handoff (h : Pins x (7569+w) (receiver inv y)) (r : Record (size n) x)
    (d : scale (w+2) ∣ n) :
    Tap x false true true ∧ Pins (resume x n) w y ∧
      resume x n 0=(inv ^^ decide (0<n)) ∧ resume x n 1=true := by
  have a : Equipped x false true true (w+2) (rewind inv y) :=
    fun j lo hi => h j (by omega) hi
  have top (j : Int) (hi : 184≤j) : rewind inv y j=prepared false true true j :=
    FromRay.high _ _ _ _ _ hi
  have matchAt (k : Int) (lo : 182-(w:Int)≤k) (hi : k<184) :
      strike x n k=pre inv y k := by
    rw [a.restore r top d (by omega) hi,rewind,FromRay.low _ _ _ _ _ hi,shift,
      Int.sub_add_cancel]
  have b := pre.contact inv y
  have digits : Packet.Has (strike x n) 182 2 (digit inv) := by
    have tab (u : Bool) (i : Fin 2) : (digit u).testBit i.val=(fixed u).testBit i.val :=
      by decide +revert +kernel
    intro i hi
    rw [matchAt _ (by omega) (by omega),←b.fit _ (by omega)]
    exact tab inv ⟨i,hi⟩
  have c := (a.tap.sense r).contact digits
  refine ⟨a.tap,?_,c.send⟩
  intro j lo hi
  rw [resume,shift,c.clean (w:=w) b (fun k hk top => matchAt k hk (by omega))
    _ (by omega) (by omega),pre,FromRay.low _ _ _ _ _ (by omega),Int.add_sub_cancel]

theorem continueAt (ds : List Guarded.Tile)
    (h : Pins x (7569+Guarded.cells ds) (receiver inv (Guarded.compile ds y)))
    (r : Record (size n) x) (d : scale (Guarded.cells ds+2) ∣ n) :
    let z := Guarded.after x (latency n+Guarded.ticks ds) (7569+Guarded.cells ds)
    (∀ i, i≤n → Trial (frame (inlet x) (129280*i)) false true true (decide (i=n))) ∧
      resume x n 0=(inv ^^ decide (0<n)) ∧
      z 0=Guarded.compute ds (inv ^^ decide (0<n)) ∧ z 1=true := by
  obtain ⟨a,l,v,g⟩ := handoff h r d
  have u := Guarded.truncated ds y l g
  rw [v,resume.actual,Guarded.after_after] at u
  exact ⟨fun _ hi => a.command r hi,v,u⟩

end Rule30.Two.Feedback.Five.Arrival
