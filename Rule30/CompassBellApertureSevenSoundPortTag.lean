import Rule30.CompassBellApertureSevenSoundPortPast
import Rule30.CompassBellApertureSevenSoundBatch

/-! Every prepared Shell trajectory feeds the same repeating test,
including indefinitely productive negative trajectories. This is
a theorem about reception. The moving Queue installation in Current
continues to use its original source-dependent appointment. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell

def cycles (t m : Nat) := 72+10*t+129*m

variable {x : Row} {t m : Nat} {b : Bool}

theorem armed (h : Shell.At x t m b) : Armed x := by
  refine ⟨Shell.start h,?_⟩
  cases b with
  | true => exact fun i l => (Shell.first h).2 i (by unfold Shell.date;omega)
  | false =>
    intro i _ a
    by_cases l : i≤t
    · exact Shell.untouched h i (by omega) a
    rw [show i=t+(i-t) by omega,run_add] at a
    exact Canal.absent (Shell.off h) ⟨_,a⟩

theorem input (h : Shell.At x t m b) :
    Armed x ∧ Clear x (cycles t m) ∧ sample x (cycles t m)=(!b) ∧
      (b=false → ∀k,sample x k=true) := by
  have a := armed h
  cases b with
  | false =>
    have g := (characterize a).2.2.mp (Shell.silent h)
    exact ⟨a,fun i _ => g i,g _,fun _ => g⟩
  | true =>
    have e := Shell.broken h
    rw [show Shell.date t m=test (cycles t m)+8 by unfold Shell.date cycles test;omega] at e
    have g := necessary a e
    exact ⟨a,g.1,g.2,by simp⟩

theorem listening (h : Shell.At x t m b) (k : Nat) (l : b=false ∨ k<cycles t m) :
    let z := run x (test k)
    Front z ∧ z 4=true ∧
    (∀v,(alarmBit.fires (run (Tower.trial z 4 v) 8) ↔ v=false)) ∧ Fired (flipCell z 4) := by
  refine live (armed h) (n:=k) ?_
  intro j p
  rcases l with a|a
  · exact (input h).2.2.2 a _
  exact (input h).2.1 j (by omega)

open Flare SparseTag

theorem current (xs : Bits) (n : Nat) (a : Bool) :
    let q := Current.clock xs n a
    let x := Current.code.row (Tide.raw xs n a)
    let t := Tide.time xs n
    let i := cycles t 0
    x=q.x ∧ Armed x ∧ Clear x i ∧
    (sample x i=false ↔ q.Mark Current.prog.size 3 (q.row (Tide.age xs n))) ∧
    (alarmBit.eventually x ↔ ∃k,sample x k=false) ∧
    (∀k<i,Fired (flipCell (run x (test k)) 4)) ∧
    (a=false → (∀k,∃j≥k,Tide.writes (Current.tape xs n false j)) ∧
      ∀k,sample x k=true ∧ Fired (flipCell (run x (test k)) 4)) := by
  have g := Current.entered xs n a
  have u := input g
  have e := Current.occupied xs n a
  have w := Current.encoded xs n a
  dsimp only
  rw [w]
  refine ⟨rfl,u.1,u.2.1,?_,(characterize u.1).1,?_,?_⟩
  · rw [u.2.2.1,Bool.not_eq_false',←e.1]
    exact iff_of_eq (congrArg (fun z => z=true) (Current.signal xs n a).2.symm)
  · exact fun k l => (listening g k (Or.inr l)).2.2.2
  exact fun d => ⟨(Current.continuing xs n).2.1,
    fun k => ⟨u.2.2.2 d _,(listening g k (Or.inl d)).2.2.2⟩⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port
