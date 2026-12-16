import Rule30.CopperPrismDate

/-! Stationary detection by a two-cell word or failure of one clock. The pin is physically high on every unmarked block including the empty continuation. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
def encoding (p : Target) (j : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start v := (socket p v j).floor+1
  data v := (socket p v j).patch (input v)

def x (j : Nat) := (encoding p j).row w

variable (j : Nat)
local notation "q" => socket p w j
local notation "v" => input w

theorem board : x p w j=(q).encoding.row v := rfl
theorem mounted : x p w j=(q).start v := (q).installed v

theorem zeroAge (n : Nat) : age n []=2^n+2^(n+1)*2 := by
  rw [age,Nat.pow_succ]
  change 2^n*5=_
  omega

theorem latch : run ((q).seed v) (q).tick ((q).port+31)=head p w j := by
  apply Eq.trans (Copper.fit ((q).original v) (q).ray (q).tick).2
  change frame ((q).clock.row ((q).entry v)) ((q).clock.P*(q).elapsed) _=_
  have e : age 0 v+(q).elapsed=age (q).command (tape p w j) := timing p w j
  rw [←(q).clock.add,Socket.entry,Nat.add_assoc,e,head]
  cases tape p w j with
  | nil =>
    rw [zeroAge,←Nat.add_assoc,Socket.ray,(q).clock.stride,Socket.bias,
      GuardBank.adjusted _ _ _ (Nat.lt_succ_self _)]
    rfl
  | cons b y =>
    rw [GuardMarch.phase,←Nat.add_assoc,Socket.ray,(q).clock.stride,Socket.bias,
      GuardBank.adjusted _ _ _ (Nat.lt_succ_self _)]
    cases b <;> simp [Bool.toNat] <;> omega

theorem pin : run (x p w j) (q).tick (q).origin=head p w j := by
  rw [mounted,Socket.start,Copper.translate,(q).place,latch]

theorem pulse : Failed (run (x p w j)) 0 ↔ Mark p w j := by
  have g := (q).panel v
  rw [mounted,Socket.start,Copper.centered,Socket.station,
    Copper.inTime g (Copper.clean g.1 (q).reserved),latch,low]

theorem first (h : Mark p w j) : Watched.Control.First (x p w j) (q).due := by
  rw [mounted]
  exact (q).firstReport (scheduled p w j h)

theorem never (h : ¬Mark p w j) (i : Nat) : ¬Watched.alarm.fires (run (x p w j) i) := by
  rw [mounted]
  intro e
  have g := (CopperGuard.Two.hitAt _ _ _).mp e
  have a := (q).panel v
  by_cases l : i<(q).tick
  · obtain ⟨_,_,_,b⟩ := Copper.clean a.1 (q).reserved
    exact b i l g
  rw [show i=(q).tick+(i-(q).tick) by omega,run_add] at g
  apply (a.block ?_).1 _ _ g
  rw [latch]
  exact Bool.ne_false_iff.mp (mt (low p w j).mp h)

theorem alarm : Watched.alarm.eventually (x p w j) ↔ Mark p w j := by
  by_cases h : Mark p w j
  · exact iff_of_true ⟨_,(first p w j h).1⟩ h
  exact iff_of_false (fun ⟨i,g⟩ => never p w j h i g) h

end Rule30.Copper.Prism
