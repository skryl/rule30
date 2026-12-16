import Rule30.CopperChimeTime

/-! The delay uses a whole multiple of thirteen links to preserve the launch residue. Any low transmits, so a general trial must screen the phase of its first arriving 01. -/
namespace Rule30.Copper.Chime
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
open CopperGuard.Two (hitAt)
variable (i : Nat)
local notation "q" => socket p w i
local notation "v" => input w
def wrap (f : Word → Socket) (g : Word → Word) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start y := (f y).floor+1
  data y := (f y).patch (g y)

theorem wrapped (f : Word → Socket) (g : Word → Word) (y : Word) :
    (wrap f g).row y=(f y).encoding.row (g y) := rfl

def encoding (p : Target) (i : Nat) := wrap (fun y => socket p y i) input
def x := (q).encoding.row v
def head := (tape p w i).headD true

theorem board : (encoding p i).row w=x p w i := wrapped (fun y => socket p y i) input w
theorem installed : x p w i=(q).start v := (q).installed v

theorem latch : run ((q).seed v) (q).tick ((q).port+31)=head p w i := by
  apply Eq.trans (Copper.fit ((q).original v) (q).ray (q).tick).2
  change frame ((q).clock.row ((q).entry v)) ((q).clock.P*(q).elapsed) _=_
  have e : age 0 v+(q).elapsed=age (q).command (tape p w i) := balance p w i
  rw [←(q).clock.add,Socket.entry,Nat.add_assoc,e,head]
  cases tape p w i with
  | nil =>
    rw [Prism.zeroAge,←Nat.add_assoc,Socket.ray,(q).clock.stride,Socket.bias,
      GuardBank.adjusted _ _ _ (Nat.lt_succ_self _)]
    rfl
  | cons b y =>
    rw [GuardMarch.phase,←Nat.add_assoc,Socket.ray,(q).clock.stride,Socket.bias,
      GuardBank.adjusted _ _ _ (Nat.lt_succ_self _)]
    cases b <;> simp [Bool.toNat] <;> omega

theorem pin : run (x p w i) (q).tick (q).origin=head p w i := by
  rw [installed,Socket.start,Copper.translate,(q).place,latch]

theorem first (h : head p w i=false) : Watched.Control.First (x p w i) (q).due := by
  rw [installed]
  have g := (q).panel v
  have a := (Copper.announce g (Copper.clean g.1 (q).reserved) ((latch p w i).trans h)).1
  exact ⟨(hitAt ..).mpr a.1,fun t l e => a.2 t l ((hitAt ..).mp e)⟩

theorem never (h : head p w i=true) (t : Nat) :
    ¬Watched.alarm.fires (run (x p w i) t) := by
  rw [installed]
  intro e
  have a := (hitAt _ _ _).mp e
  have g := (q).panel v
  by_cases l : t<(q).tick
  · obtain ⟨_,_,_,b⟩ := Copper.clean g.1 (q).reserved
    exact b t l a
  rw [show t=(q).tick+(t-(q).tick) by omega,run_add] at a
  exact (g.block ((latch p w i).trans h)).1 _ _ a

theorem links : (q).links=13*((q).tick+(q).period) := by
  have g : 0<(q).period := Nat.two_pow_pos _
  have a : (q).allowance=1677*((q).tick+(q).period) := by
    change (q).period*(1677*((q).elapsed+1))=1677*((q).period*(q).elapsed+(q).period)
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_one]
  rw [Socket.links,a];omega

theorem arrival : (q).due%13=7 ↔ (q).tick%13=0 := by
  rw [Socket.due,links];omega

end Rule30.Copper.Chime
