import Rule30.WatchHeadCanalTwinNorFIFOSource

/-! An actual trace of the first 12n+9 commands, the entire
remaining tape at every subsequent command, and a separate raw
observer at the same absolute site for all n and both input bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
open Meter.Thirteen
open TwinGate.Line (Answers)
set_option Elab.async false

def count (n : Nat) := 4*n+3
def duration (n : Nat) := Write.duration (count n)
def start (n m : Nat) := Write.start (count n) m
def install (n m : Nat) (a b : Bool) (e : Row) :=
  Write.install (code n) (initial a b) e m

def Alarms (y : Nat → Row) (n m : Nat) (a b : Bool) :=
  let r := Tag.rows y (duration n) m
  (∀i,Cycle.Covers (a,b) i → Tag.readAt r i=(current n a b (commands n+i)).tape) ∧
  ((∃t,Cycle.alarm y t) ↔ halt n a b) ∧
  Answers y (a && b) (tick (duration n) m) ∧
  (halt n a b → FirstAt (fun i => CTS.halted (current n a b i)) (12*n+20) ∧
     Cycle.Miss r 86) ∧
  (¬halt n a b → Link.Quiet r)

theorem alarms {y : Nat → Row} {n m : Nat} {a b : Bool}
    (h : Tag.Executes y (duration n) m (!a,!b)) : Alarms y n m a b := by
  have p : Tag.input (!a,!b)=(a,b) := by simp [Tag.input]
  have q : accepts (!a,!b)=(a && b) := by cases a <;> cases b <;> rfl
  obtain ⟨g,v,s⟩ := h
  rw [p] at g s
  rw [q] at v
  refine ⟨?_,s.trans (outcome n a b).symm,v,?_,?_⟩
  · intro i e
    rw [after]
    exact g.1 i e
  · intro u
    exact ⟨first n a b u,(g.2.2.2 ((outcome n a b).mp u)).2⟩
  intro u
  exact g.2.2.1 (fun b => u ((outcome _ _ _).mpr b))

theorem result (n m : Nat) (a b : Bool) (e : Row) :
    let x := install n m a b e
    Trace x (start n m) (tape n a b) (count n) ∧
    Alarms (run x) n m a b := by
  have l : (code n).length=count n := (sizes n).2.2
  have g := (fitted n a b).trace (Write.mounted (code n) (initial a b) e m)
  have r := Write.result (code n) (initial a b) e m
  rw [l] at g
  rw [l,evalCode] at r
  exact ⟨g,alarms r⟩

theorem sameControls (n m : Nat) (a b c d : Bool) (e : Row) (j : Int)
    (u : j≠start n m+10) (v : j≠start n m+6) :
    install n m a b e j=install n m c d e j := by
  apply Write.inputs
  · rw [show (code n).length=count n from (sizes n).2.2];exact u
  rw [show (code n).length=count n from (sizes n).2.2];exact v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
