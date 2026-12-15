import Rule30.CompassBellCrestTempoFieldCarryRecurSignal

/-! Every command in an arbitrary stream uses a new real pair of
Queue contacts at two fixed absolute windows. An eventually periodic
operand stream has an ultimately periodic west and a blank east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
open Pulse (Word)
open Rule30.HiddenTile
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Fir (view)

abbrev Menu := Nat → Bool
def stream (m : Menu) : Guarded.Stream := fun i => turn (m i)
def ground (m : Menu) := Guarded.tape (stream m)
def initial (m : Menu) := Guarded.seed (stream m)
def Loaded (m : Menu) (k : Nat) (x : Row) := LeftEq x (ground m k)
def state (m : Menu) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => result (state m s k) (m k)
def gate (x : Row) (k : Nat) := run x (period*k)
def emits (m : Menu) (a : Bool) (i : Nat) := state m a (i+1)

variable {x y : Row} {m : Menu} {a b : Bool} {n i k t : Nat}

theorem activated (m : Menu) (a : Bool) :
    Loaded m 0 (initial m a) ∧ initial m a 0=a :=
  ⟨fun _ hi => if_pos hi,by simp [initial,Guarded.seed]⟩

theorem periodic (m : Menu) (a : Bool) (h : 0<k) (e : ∀j,n≤j → m (j+k)=m j) :
    Rotor.Front.Pulse.eventuallyRepeats (initial m a) :=
  Guarded.periodic (stream m) a n k h (fun i l => congrArg turn (e i l))

theorem Guard.returned (h : Guard x (Oak.drive.make y) a) :
    LeftEq (Oak.drive.exit x) y ∧ Oak.drive.exit x 0=a := by
  obtain ⟨_,l,f,_⟩ := Oak.drive.send h.1 h.2.2
  rw [Oak.action,h.2.1,Bool.not_not] at f
  exact ⟨l,f⟩

theorem Guard.wave (g : Guard x (Oak.drive.make y) a) (h : t≤121714) :
    run x t (-23)=Oak.wave a t := by
  have z : LeftEq x (Rearm.tile (Ash.command true) y) := g.1
  have q := (Rearm.tile.load z g.2.2).1
  have f : Rearm.align x (Ash.command true)=view x (-Rearm.pin 1) := by
    funext i
    exact congrArg x (Int.add_comm i _)
  rw [f] at q
  change Rearm.Armed (view x (-Rearm.pin 1)) 1 at q
  have v : view x (-Rearm.pin 1) (Rearm.pin 1)=(!a) := by
    rw [view,show -Rearm.pin 1+Rearm.pin 1=0 by omega,g.2.1]
  have e : run (view x (-Rearm.pin 1)) t (Ash.probe 1)=run x t (-23) := by
    rw [Fir.view_run,view,show -Rearm.pin 1+Ash.probe 1= -23 by unfold Ash.probe;omega]
  rw [←e,Oak.wave]
  split
  · rw [Ash.scanned q.feed (by assumption),v]
  exact Ash.passed q.feed v (by unfold Rearm.elapsed;split <;> omega)
    (by unfold Ash.probe Rearm.pin Rearm.stop;omega)

theorem blockTwo (d e : Guarded.Tile) (x : Row) :
    (Guarded.block d [e]).make x=d.make (e.make x) := rfl

attribute [local irreducible] coast

theorem jobMake (b : Bool) : (job b).make=cover b := by simp only [job]

theorem turnMake (b : Bool) (x : Row) : (turn b).make x=cover b (Oak.drive.make x) := by
  rw [turn,blockTwo]
  exact congrFun (jobMake b) (Oak.drive.make x)

theorem Loaded.covered (h : Loaded m i x) :
    LeftEq x (cover (m i) (Oak.drive.make (ground m (i+1)))) :=
  by
    have p := Guarded.supply (stream m) i
    rw [stream,turnMake] at p
    exact LeftEq.trans h p

theorem Loaded.transmit (h : Loaded m i x) :
    Guard (out x) (Oak.drive.make (ground m (i+1))) (result (x 0) (m i)) :=
  emitted h.covered

theorem Loaded.next (h : Loaded m i x) :
    Loaded m (i+1) (run x period) ∧ run x period 0=result (x 0) (m i) := by
  have g := h.transmit.returned
  rwa [home] at g

theorem later (x : Row) (i : Nat) : gate x (i+1)=run (gate x i) period := by
  rw [gate,gate,Nat.mul_succ,run_add]

theorem Loaded.live (h : Loaded m 0 x) (i : Nat) :
    Loaded m i (gate x i) ∧ gate x i 0=state m (x 0) i := by
  induction i with
  | zero => exact ⟨h,rfl⟩
  | succ i ih =>
    rw [later,state,←ih.2]
    exact ih.1.next

theorem Loaded.signals (h : Loaded m 0 x) :
    Signals (run x) (emits m (x 0)) := by
  intro i t l
  obtain ⟨u,p⟩ := h.live i
  have f := u.transmit.wave l
  rw [out,Fir.view_run,view,gate,←run_add,←run_add] at f
  rw [emits,state,←p,anchor,Nat.add_assoc]
  exact f

theorem independent (m : Menu) (a : Bool) :
    Signals (run (initial m a)) (emits m a) := by
  have g := (activated m a).1.signals
  rwa [(activated m a).2] at g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
