import Rule30.CompassBellCrestTrainFlexible
import Rule30.CompassBellCrestTrainSource

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open HiddenTile
open Register (detector)
open Pulse (Word)
open Swap (lift extent join act)

def prefixOps (h m n : Nat) : Nat → List Buffer.Command
  | 0 => []
  | i+1 => prefixOps h m n i++
      (List.replicate (span h i-1) Buffer.pass++[digit (m/2^i) (n/2^i)])

def past (a : Input) := prefixOps a.h a.m a.n
def plan (a : Input) := past a a.h++[instruction a a.h]
def packets (w : Word) :=
  let h := height w
  let m := leftCount w
  let n := rightCount w
  lift (prefixOps h m n h++[digit (m/2^h) (n/2^h)])
def distance (w : Word) := space (height w)
def code := HistoryTag.attach (Turn.variableCode distance packets)
def board (a : Input) := code.row (seed a)
def time (h : Nat) := Turn.report (space h) (Turn.duration (length h))

theorem parser (a : Input) : packets (seed a)=lift (plan a) := by
  obtain ⟨p,l,r⟩ := parse a
  unfold packets;dsimp only;rw [p,l,r];rfl

theorem range (a : Input) : distance (seed a)=space a.h := by rw [distance,(parse a).1]

theorem recurrence (a : Input) (i : Nat) :
    past a (i+1)=past a i++(List.replicate (span a.h i-1) Buffer.pass++[instruction a i]) :=
  rfl

theorem pastSize (a : Input) (i : Nat) : (past a i).length=total a.h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [recurrence,List.length_append,ih,List.length_append,List.length_replicate,total]
    have q : 2≤span a.h i := Nat.le_trans (spanPos _ _) (Nat.le_add_right _ _)
    simp;omega

theorem gates (a : Input) : (lift (plan a)).length=length a.h := by
  rw [extent,plan,List.length_append,pastSize];rfl

theorem execute (a : Input) (i : Nat) : Buffer.applyAll false (past a i)=carry a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [recurrence,Buffer.append,ih,Buffer.append,Buffer.unchanged];rfl

theorem decision (a : Input) : Turn.applyAll false (lift (plan a))=decide a.hit := by
  rw [act,plan,Buffer.append,execute];exact terminalBit a

theorem installed (a : Input) : Turn.State (board a) (space a.h) false (lift (plan a)) := by
  have z := Turn.flexible distance packets (seed a)
  rw [parser,range] at z
  exact z

theorem size (a : Input) :
    (code.data (seed a)).length=282*space a.h+371*length a.h+578+2*(seed a).length+2 := by
  have z := Turn.variableSize distance packets (seed a)
  rw [parser,gates,range] at z
  exact z

theorem exact (a : Input) (t : Nat) :
    detector.fires (run (board a) t) ↔ t=time a.h ∧ a.hit := by
  rw [(installed a).correct (by rw [gates];exact enough _),gates,decision,decide_eq_true_eq]
  rfl

theorem eventually (a : Input) :
    detector.eventually (board a) ↔ Halts CTS.next target.marked (initial (seed a)) := by
  rw [accepts]
  exact ⟨fun ⟨_,u⟩ => ((exact a _).mp u).2,fun p => ⟨_,(exact a _).mpr ⟨rfl,p⟩⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
