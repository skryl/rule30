import Rule30.CompassBellCrestTempoFieldCarryChoralTurn

/-! The same Oak signal epochs and feedback law as before.
The new stationary probe also compares every tick in the gaps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Fir (view)

def stream (m : Menu) : Guarded.Stream := fun i => turn (m i)
def ground (m : Menu) := Guarded.tape (stream m)
def initial (m : Menu) := Guarded.seed (stream m)
def Loaded (m : Menu) (k : Nat) (x : Row) := LeftEq x (ground m k)
variable {x y : Row} {m : Menu} {a b : Bool} {n i k t : Nat}

theorem activated (m : Menu) (a : Bool) :
    Loaded m 0 (initial m a) ∧ initial m a 0=a :=
  ⟨fun _ hi => if_pos hi,by simp [initial,Guarded.seed]⟩

theorem periodic (m : Menu) (a : Bool) (h : 0<k) (e : ∀j,n≤j → m (j+k)=m j) :
    Rotor.Front.Pulse.eventuallyRepeats (initial m a) :=
  Guarded.periodic (stream m) a n k h (fun i l => congrArg turn (e i l))

theorem Loaded.covered (h : Loaded m i x) :
    LeftEq x (cover (m i) (Oak.drive.make (ground m (i+1)))) :=
  by
    have p := Guarded.supply (stream m) i
    rw [stream,turnMake] at p
    exact LeftEq.trans h p

theorem Loaded.transmit (h : Loaded m i x) :
    Recur.Guard (Recur.out x) (Oak.drive.make (ground m (i+1))) (Recur.result (x 0) (m i)) :=
  emitted h.covered

theorem Loaded.next (h : Loaded m i x) :
    Loaded m (i+1) (run x period) ∧ run x period 0=Recur.result (x 0) (m i) := by
  have g := h.transmit.returned
  rwa [Recur.home] at g

theorem Loaded.live (h : Loaded m 0 x) (i : Nat) :
    Loaded m i (Recur.gate x i) ∧ Recur.gate x i 0=Recur.state m (x 0) i := by
  induction i with
  | zero => exact ⟨h,rfl⟩
  | succ i ih =>
    rw [Recur.later,Recur.state,←ih.2]
    exact ih.1.next

theorem Loaded.signals (h : Loaded m 0 x) :
    Signals (run x) (emits m (x 0)) := by
  intro i t l
  obtain ⟨u,p⟩ := h.live i
  have f := u.transmit.wave l
  rw [Recur.out,Fir.view_run,view,Recur.gate,←run_add,←run_add] at f
  rw [emits,Recur.state,←p,Recur.anchor,Nat.add_assoc]
  exact f

theorem independent (m : Menu) (a : Bool) :
    Signals (run (initial m a)) (emits m a) := by
  have g := (activated m a).1.signals
  rwa [(activated m a).2] at g


theorem equal (g : Loaded m 0 x) (h : Loaded m 0 y) (e : x 0=y 0) (t : Nat) :
    run x t probe=run y t probe := by
  let k := t/period
  let i := t%period
  have f := g.live k
  have q := h.live k
  have p := compare f.1.covered q.1.covered
    (by rw [f.2,q.2,e]) (t:=i) (by unfold i period;omega)
  rw [show t=period*k+i by unfold i k period;omega,run_add,run_add]
  exact p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
