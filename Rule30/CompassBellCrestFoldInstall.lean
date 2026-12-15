import Rule30.CompassBellCrestFoldParser
import Rule30.CompassBellCrestBorrowTag

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open Pulse (Word)
open HiddenTile
open Difference (detector firstAt)

def compile (w : Word) := jobs (script (parse w))
def code := HistoryTag.attach (Restart.code compile)
def board (xs : Data) := code.row (seed xs)

theorem limit (w : Word) : HistoryTag.cap (Restart.code compile) w=3760 := by
  simp only [HistoryTag.cap,Restart.code,Restart.install,List.length_ofFn,compile,radius]
  unfold Restart.base;omega

theorem installed (xs : Data) : Holds (script xs) (board xs) := by
  have g : compile (seed xs)=jobs (script xs) := by rw [compile,parsed]
  have p : Restart.State (compile (seed xs)) ((Restart.code compile).row (seed xs)) :=
    Restart.initial _ _
  rw [g] at p
  intro i hi
  rw [radius] at hi
  rw [board,code,HistoryTag.below _ _ (by rw [limit];omega)]
  exact p i (by rw [radius];exact hi)

theorem duration (v : Letters) :
    Restart.duration (jobs v)=41069*v.length+24140 := by
  induction v with
  | nil => decide
  | cons p v ih =>
    change Restart.duration (job p::jobs v)=_
    rw [Restart.duration,radius,ih,List.length_cons,
      show Difference.stop (job p).threshold (job p).word.length=24004 by change Difference.stop 1 3=24004;decide,
      show Restart.gap 3771=17065 by decide]
    omega

theorem patch (xs : Data) :
    (code.data (seed xs)).length=100344+164276*(script xs).length+2*(seed xs).length := by
  rw [code,HistoryTag.extent,HistoryTag.tip,limit]
  simp only [Restart.code,Restart.install,Restart.base,compile,parsed,duration]
  omega

variable {xs : Data} {k : Nat} {b : Bool}

theorem Found.physical (e : Found xs 1 k b) :
    firstAt (board xs) (whenAt k b) :=
  Fold.physical (installed _) (e.event (room _))

theorem Equal.quiet (e : Equal xs) : ¬detector.eventually (board xs) :=
  Fold.quiet (installed _) (e.flat _ _)

theorem eventually (xs : Data) :
    detector.eventually (board xs) ↔ Halts CTS.next target.marked (initial (seed xs)) := by
  rw [accepts]
  refine ⟨fun p e => e.quiet p,?_⟩
  intro g
  obtain ⟨_,_,e⟩ := complete (room xs) g 1
  exact ⟨_,e.physical.1⟩

theorem exact (xs : Data) (t : Nat) :
    firstAt (board xs) t ↔ ∃ k b, Found xs 1 k b ∧ t=whenAt k b := by
  constructor
  · intro h
    have q : ¬Equal xs := fun g => g.quiet ⟨_,h.1⟩
    obtain ⟨k,b,e⟩ := complete (room xs) q 1
    exact ⟨k,b,e,Nat.le_antisymm (h.2 _ e.physical.1) (e.physical.2 t h.1)⟩
  rintro ⟨_,_,g,rfl⟩;exact g.physical

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
