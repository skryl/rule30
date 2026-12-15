import Rule30.WatchHeadCanalDirectClock
import Rule30.WatchHeadCanalTwice

/-! The prior pair has identical command times through a genuine
append. The child pair instead switches a generated symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct
open Kind
open Compass.Pulse (Word)

def source (q : Kind) (b : Bool) := CTS.initial (prog q) (tape q b)
def marked (q : Kind) (b : Bool) := Halts CTS.next (goal q).marked (source q b)
def nextTape (q : Kind) (b : Bool) : Word :=
  if q=prior then [b,false] else if b then [true] else []
def length (q : Kind) (b : Bool) :=
  if q=prior then 257 else if b then 49 else 3

variable (q : Kind) (n : Nat) (b : Bool)

theorem skipped : ¬(goal q).marked (source q b) :=
  fun g => (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)

theorem before :
    (CTS.next (source q b)).tape=nextTape q b ∧
    ((goal q).marked (CTS.next (source q b)) ↔ b=true) := by
  cases q <;> cases b <;>
    simp [source,CTS.initial,CTS.next,prog,tape,nextTape,goal,Plan.Target.marked] <;> rfl

theorem no : ¬marked q false := by
  rintro ⟨i,g⟩
  have h : CTS.halted (iterateSource CTS.next (source q false) 3) := by cases q <;> rfl
  by_cases e : i<3
  · have l : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases l with rfl|rfl|rfl
    · exact skipped q false g
    · exact Bool.false_ne_true ((before q false).2.mp g)
    cases q <;> cases g <;> contradiction
  rw [show i=3+(i-3) by omega,Latch.Scan.add] at g
  exact Queue.silent (p:=goal q) h _ g

theorem verdict : marked q b ↔ b=true := by
  cases b
  · exact iff_of_false (no q) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨1,(before q true).2.mpr rfl⟩⟩

theorem firstMove :
    let x := sender q n b
    x.RawMove (Fast.shape (prog q)) (x.row 0) (length q b) ∧
    x.State (CTS.next (source q b)) (length q b) ∧
    (x.Mark 2 1 (x.row (length q b)) ↔ b=true) ∧
    x.E+length q b=launch 3 (nextTape q b) := by
  intro x
  have m : x.RawMove (Fast.shape (prog q)) (x.row 0) (length q b) := by
    cases q
    · apply (x.rawMove (loaded prior n b) (n:=0) (j:=0) (b:=true) (w:=[b]) rfl _).mpr
      cases b <;> decide +kernel
    apply (x.rawMove (loaded child n b) (n:=0) (j:=0) (b:=b) (w:=[]) rfl _).mpr
    cases b <;> decide +kernel
  have g := ((x.rawTransition (loaded q n b) (x.start (w:=tape q b) rfl)).2 _ m).2
  rw [Nat.zero_add] at g
  refine ⟨m,g,(x.mark (p:=goal q) g).symm.trans (before q b).2,?_⟩
  change launch 0 (tape q b)+length q b=_
  cases q <;> cases b <;> decide +kernel

theorem output :
    Watched.alarm.eventually ((code q n).row (tape q b)) ↔
      Halts CTS.next (goal q).marked (source q b) := by
  rw [placed,decision]
  exact (verdict _ _).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct
