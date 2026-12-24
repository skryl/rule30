import Rule30.QueueDialRippleEcho

/-! No front or rear wall is an argument to this observer.
A pop uses the station pulses. An append uses the records.
They use the same one temporary echo lane consecutively. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line
open Beacon (Wall)

def path (p : CTS.Program) (x : Row) (d : Nat) : Nat → Nat → Prop
  | 0,t => t=d+2
  | n+1,t =>
    ∃s b,path p x d n s ∧ Orbit.answer (Orbit.packet x s)=some b ∧
      ∃u,pop x s b u ∧ Orbit.write x (production p (3*n) b) u t

variable (p : CTS.Program) (w : Word)

theorem step (n s : Nat) (a : Wall) (b : Bool) (v : Word) (t : Nat)
    (h : Orbit.here p w n s a) (g : Orbit.answer (Orbit.packet root s)=some b) :
    (∃u,pop root s b u ∧ Orbit.write root v u t) ↔
      ∃q u,Orbit.pop a s b u q ∧ Orbit.write root v (s+u) t := by
  have y := (Orbit.sound p w n s a h).2
  obtain ⟨r,e,_⟩ := Orbit.active _ _ _ _ _ _ h
  rw [y,Orbit.decode] at g
  cases k : flow p w n with
  | nil => rw [k] at g;contradiction
  | cons c z =>
    rw [k,List.head?_cons] at g
    obtain rfl := Option.some.inj g
    rw [k] at y
    constructor
    · rintro ⟨u,h1,h2⟩
      rw [y,popped] at h1
      rw [h1,Orbit.written] at h2
      exact ⟨_,(Orbit.advanced n v c z t a s _ r e y).mpr ⟨h2,rfl⟩⟩
    rintro ⟨q,h1⟩
    have h2 := ((Orbit.advanced n v c z t a s q r e y).mp h1).1
    exact ⟨_,by rw [y,popped],(Orbit.written _ _ _ _).mpr h2⟩

theorem route (n t : Nat) :
    path p root (body w) n t ↔ ∃a,Orbit.here p w n t a := by
  induction n generalizing t with
  | zero =>
    constructor
    · exact fun e => ⟨_,e,rfl⟩
    rintro ⟨a,y,_⟩;exact y
  | succ n ih =>
    rw [path]
    constructor
    · rintro ⟨s,b,y,g,k⟩
      obtain ⟨a,h⟩ := (ih s).mp y
      obtain ⟨q,u,l,r⟩ := (step p w n s a b _ _ h g).mp k
      exact ⟨q,s,a,b,h,g,u,l,r⟩
    rintro ⟨q,s,a,b,h,g,l⟩
    exact ⟨s,b,(ih s).mpr ⟨a,h⟩,g,(step p w n s a b _ _ h g).mpr ⟨q,l⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
