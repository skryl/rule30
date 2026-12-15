import Rule30.CompassBellCrestSwapInstall
import Rule30.CompassBellCrestBorrowStream

/-!
Execute each digit and propagation operation with a direct-input
Turn packet. Its output at the next contact is again a single bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
open HiddenTile
open Register (detector)
open Pulse (Word)

def lift (rs : List Buffer.Command) := rs.map fun a => Turn.describe a.next
def packets (w : Word) := lift (compile w)
def code := HistoryTag.attach (Turn.zero packets)
def board (a : Input) := code.row a.seed
def space (h : Nat) := Turn.margin (length h)
def time (h : Nat) := Turn.read (length h)

theorem extent (rs : List Buffer.Command) : (lift rs).length=rs.length := by
  rw [lift,List.length_map]

theorem join (as rs : List Buffer.Command) : lift (as++rs)=lift as++lift rs := by
  rw [lift,lift,lift,List.map_append]

theorem act (rs : List Buffer.Command) (e : Bool) :
    Turn.applyAll e (lift rs)=Buffer.applyAll e rs := by
  induction rs generalizing e with
  | nil => rfl
  | cons a rs ih =>
    rw [lift,List.map_cons,Turn.applyAll,Turn.universal,Buffer.applyAll]
    exact ih _

theorem installed (a : Input) : Turn.State (board a) (space a.h) false (lift (plan a)) := by
  have z := Turn.tagged packets a.seed
  rw [packets,parser,extent,spanAll] at z
  exact z

theorem exact (a : Input) (t : Nat) :
    detector.fires (run (board a) t) ↔ t=time a.h ∧ a.hit := by
  have q : (lift (plan a)).length=length a.h := (extent _).trans (spanAll _)
  rw [(installed a).correct (by rw [q];exact Nat.le_refl _),q,act,decision,decide_eq_true_eq]
  rfl

theorem eventually (a : Input) :
    detector.eventually (board a) ↔ Halts CTS.next target.marked (initial a.seed) := by
  rw [a.verdict]
  exact ⟨fun ⟨_,u⟩ => ((exact a _).mp u).2,fun p => ⟨_,(exact a _).mpr ⟨rfl,p⟩⟩⟩

theorem size (a : Input) :
    time a.h=5520+5926*length a.h ∧
    (code.data a.seed).length=23138+24623*length a.h+2*a.seed.length+2 := by
  have z := And.intro (Turn.bounds packets a.seed false).1 (Turn.tagSize packets a.seed)
  rw [packets,parser,extent,spanAll] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
