import Rule30.FlareBobbinMatchPair

/-! On every word the stationary detector compares the two group counts. Equal lengths give an exact first date. Unequal lengths preserve the oscillator forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open ForwardLoom.Bobbin.Machine (Wire)
open Pulse (Word)
open Center.Reverse (word)
open Center (word_bit)
open Fast (Clock Top)
open Port (Rest)
open Resend (opened)
open Resend.Train (packet)
set_option Elab.async false
variable {i j k t r n : Nat} {x : Row} {a : Int} {w : Word} {u v : Bool}

/-- For proof and diagnostics only. Neither encoder nor detector uses this index. -/
def front (w : Word) := 11*min (lengths w).1 (lengths w).2

theorem rest (w : Word) : Rest (code.row w) (site (front w)) := by
  rw [place];exact (atFront w).rest

theorem both (h : (lengths w).1=(lengths w).2) :
    Face (code.row w) (front w) true true := by
  rw [place,front]
  have a := atFront w
  dsimp only at a
  rw [h,Nat.min_self,decide_eq_true (Eq.refl _)] at a
  rw [h,Nat.min_self]
  exact a

theorem apart (h : (lengths w).1≠(lengths w).2) :
    Rounds.Protected (run (code.row w) 9) (front w+1) 10 ∧
    ForwardLoom.Bobbin.Machine.protectedRun (code.row w) (front w) := by
  rw [place]
  have d : decide (min (lengths w).1 (lengths w).2=(lengths w).1)≠
      decide (min (lengths w).1 (lengths w).2=(lengths w).2) := by
    rcases Nat.lt_or_gt_of_ne h with l|l
    · rw [Nat.min_eq_left (by omega),decide_eq_true (Eq.refl _),decide_eq_false h];decide
    rw [Nat.min_eq_right (by omega),decide_eq_false (Ne.symm h),decide_eq_true (Eq.refl _)];decide
  exact ⟨(atFront w).shield d,(atFront w).safe d⟩

theorem fixed (w : Word) :
    Column.detects (code.row w) ↔ (lengths w).1=(lengths w).2 := by
  rw [Column.equivalence (rest w).ready.armed]
  constructor
  · exact fun y => Classical.byContradiction (fun h =>
      ForwardLoom.Bobbin.Machine.protected_quiet (apart h).2 y)
  exact fun h => ForwardLoom.Bobbin.Machine.retry_rings (both h).send

theorem exactAlarm (h : (lengths w).1=(lengths w).2) :
    Column.initialPair (code.row w) (126+286*(lengths w).1) ∧
    Column.Heartbeat.breaks (code.row w) (127+286*(lengths w).1) := by
  have a := (both h).date.2
  rw [front,Nat.min_eq_left (by omega),show 26*(11*(lengths w).1)=286*(lengths w).1 by omega] at a
  exact a

theorem wireOf (p : Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source w) ↔
    (lengths w).1=(lengths w).2) : Wire ForwardLoom.Bobbin.source code (front w) w :=
  ⟨rest w,fun h => (both (p.mp h)).send,fun h => (apart (fun e => h (p.mpr e))).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
