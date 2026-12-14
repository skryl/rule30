import Rule30.ForwardDelayStart

/-!
At the start of a command the observation lag depends only on
the program and step. The clock depends only on those and the
current tape length. None of the actual letters or the past
elapsed time are kept in the controller at those boundaries.
-/
namespace Rule30.ForwardDelay
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel install production)
open Pulse (Word)
open CTS (Program Config)
open ForwardSlice (device)

def location (p : Program) : Nat → Int
  | 0 => 0
  | n+1 => (panel p).tap (3*n+2)-1

def event (p : Program) (n : Nat) (w : Word) : Rig :=
  ⟨shape p (3*n) w,view (install p (3*n) w) (opening (beat p (3*n))) (location p n)⟩

theorem position (p : Program) (n : Nat) :
    (panel p).tap (3*n+1)≤location p n ∧ location p n≤0 := by
  cases n with
  | zero => exact ⟨Int.le_of_lt (ForwardQueue.clearance p _),Int.le_refl _⟩
  | succ n =>
    have b := ForwardQueue.clearance p (3*n+2)
    have a := (panel p).decreasing (by omega : 3*n+2<3*(n+1)+1)
    rw [location]
    omega

theorem active (p : Program) (n : Nat) (w : Word) :
    Active (Config.mk (Queue.phase p (3*n)) w) (event p n w) :=
  ⟨3*n,location p n,rfl,rfl,rfl,position p n⟩

theorem beginEvent (p : Program) (w : Word) :
    arm (device p) (beat p (Queue.limit 0 w)) ((Queue.code p).row w)=event p 0 w := by
  simp [arm,event,location,ForwardSlice.period,shape,Queue.phase,beat,zero,Queue.encoded]

theorem advance (p : Program) (n : Nat) (b : Bool) (w : Word) :
    (event p n (b::w)).advance (device p) b=
      event p (n+1) (w++production p (3*n) b) := by
  have z := encounter p (3*n) (b::w) (position p n).1 (position p n).2
  dsimp only at z
  simp only [event,Rig.advance,Rig.sense,
    show (shape p (3*n) (b::w)).front=beat p (3*n) from rfl,
    z,grow,Nat.mul_succ,show location p (n+1)=(panel p).tap (3*n+2)-1 from rfl,settle]

theorem sameClock (p : Program) (n : Nat) {u v : Word} (h : u.length=v.length) :
    (event p n u).clock=(event p n v).clock := widthOnly _ _ h

theorem opposite (p : Program) (n : Nat) (w : Word) :
    (event p n (false::w)).clock=(event p n (true::w)).clock ∧
    (event p n (false::w)).sense.value=some false ∧
    (event p n (true::w)).sense.value=some true :=
  ⟨sameClock p n (by simp),(active p n (false::w)).head,(active p n (true::w)).head⟩

theorem immediate {p : Program} {v : Config p} {s : Rig} (h : Active v s) :
    v.tape.head?=some true ↔ (visit s.clock.front s.scene).held=some false := by
  have y := h.head
  obtain ⟨j,i,_,t,e,u,l⟩ := h
  have d := difference p j (j+1) v.tape
  have a := narrow p (j+1)
  rw [twiceBeat] at d a
  have b := first d (multiple p j) u (by omega)
  rw [←y,Rig.sense,read,t,e,show (shape p j v.tape).front=beat p j from rfl,b]
  dsimp only [Option.getD]
  cases frame (install p j v.tape) (beat p j) ((panel p).tap (j+1)) <;>
    simp [ForwardSlice.combine] <;> split <;> simp

end Rule30.ForwardDelay
