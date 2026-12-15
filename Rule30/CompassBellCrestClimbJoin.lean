import Rule30.CompassBellCrestClimbBase

/-!
Split a pass into consecutive ordered records. This controls
the phase of every part as well as the exact output queue.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Plan (Target erase)
open Aligned (colours roots after)

variable {q : Phase} {u v : Tape} {s : target.Frame}

theorem rootsOf (h : Matches s q u) : roots target s=hits q u := by
  rw [roots,h.1,h.2,read]

theorem reports (h : Matches s q u) : ¬target.reports s ↔ No q u := by
  rw [Aligned.reports,rootsOf h];rfl

theorem move (h : Matches s q u) :
    Matches (target.advance s) (finalPhase q u) (output q u) := by
  constructor
  · change after target s=_
    rw [Aligned.sourcePhase,h.1,h.2,ending]
  rw [Uniform.written,rootsOf h,written];rfl

theorem finalAppend (q : Phase) (u v : Tape) :
    finalPhase q (u++v)=finalPhase (finalPhase q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => rw [List.cons_append,finalPhase,ih];rfl

theorem hitsAppend (q : Phase) (u v : Tape) :
    hits q (u++v)=hits q u++hits (finalPhase q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => rw [List.cons_append,hits,ih];rfl

theorem outputAppend (q : Phase) (u v : Tape) :
    output q (u++v)=output q u++output (finalPhase q u) v := by
  rw [output,writes,hitsAppend,List.flatMap_append];rfl

theorem markerAppend (q : Phase) (u v : Tape) :
    markers (hits q (u++v))=markers (hits q u)++markers (hits (finalPhase q u) v) := by
  rw [hitsAppend,markers,List.filter_append];rfl

theorem noAppend (q : Phase) (u v : Tape) :
    No q (u++v) ↔ No q u ∧ No (finalPhase q u) v := by
  rw [No,hitsAppend,List.mem_append,not_or];rfl

def original (w : Word) := colours target (phase false) w
def line (w : Word) := writes (original w)
def start (w : Word) := Aligned.residue target w.length

theorem begin (w : Word) : roots target (target.start w)=original w := by
  rw [roots,Target.start,Plan.erase_pack];rfl

theorem first (w : Word) :
    Matches (target.advance (target.start w)) (start w) (line w) := by
  constructor
  · change after target (target.start w)=_
    rw [Aligned.sourcePhase,Target.start,Plan.erase_pack];rfl
  rw [Uniform.written,begin,written];rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
