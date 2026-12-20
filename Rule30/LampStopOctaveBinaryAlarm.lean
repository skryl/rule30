import Rule30.LampStopOctaveBinary
import Rule30.LampStopOctaveAlarm

/-!
One ordinary orbit reads the selected counter and then the other
counter. The junction and terminal register are both generated on
this same orbit. The final stationary event is equivalent to being
stopped after three instructions, including earlier absorbing stops.
-/
namespace Rule30.LampStop.Octave.Three
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter.Dock (date)

variable {Q : Type} (p : Program Q) (q : Q) (u v : List Bool)

def board := install 0 (script p q u v)
def deadline := 3552*(120*(u.length+v.length+2)+2)+7003
def ready := 3552*(120*u.length)
def finishTick := 3552*(120*(u.length+v.length+1)+2)
def port := origin (deadline u v) (120*(v.length+2)+2)

theorem total : steps (script p q u v)=deadline u v := by
  rw [steps,code_length,deadline]

theorem remaining : (seam++tail p q v).length=120*(v.length+2)+2 := by
  simp only [seam,tail,body,List.length_append,List.length_cons,List.length_nil,width,size]
  omega

theorem junction :
    Edge (run (board p q u v) (ready u)) (port u v) .a (count (value u)) ∧
    ∀r,r<port u v → run (board p q u v) (ready u) r=west (deadline u v) (seam++tail p q v) r := by
  have h := through 0 (stream shift u) (seam++tail p q v)
  have e : execute (stream shift u) 0=count (value u) := counted u 0
  dsimp only at h
  rw [←List.append_assoc,←script,total,remaining,width,e] at h
  exact h

theorem terminal :
    let i := execute (stream shift u ++ seam ++ body p q v) 0
    let j := origin (deadline u v) 120
    Edge (run (board p q u v) (finishTick u v)) j .a i ∧
    ∀r,r<j → run (board p q u v) (finishTick u v) r=west (deadline u v) (compile (select p q)) r := by
  have h := through 0 (stream shift u ++ seam ++ body p q v) (compile (select p q))
  have l : (stream shift u ++ seam ++ body p q v).length=120*(u.length+v.length+1)+2 := by
    simp only [seam,body,List.length_append,List.length_cons,List.length_nil,width,size]
    omega
  dsimp only at h
  rw [List.append_assoc (stream shift u ++ seam),←tail,←script,total,l,size] at h
  exact h

theorem outside :
    HiddenTile.Restart.Past (board p q u v)
      (limit (deadline u v) (120*(u.length+v.length+2)+2)) ∧
    ∀r,origin (deadline u v) (120*(u.length+v.length+2)+2)+305≤r → board p q u v r=false := by
  have h := Octave.outside 0 (script p q u v)
  dsimp only at h
  rw [total,code_length] at h
  exact h

variable (s : Two.Config Q) (fit : Fits p s u v)
include fit

theorem stopped (t : Nat) :
    detector.fires (run (board p s.pc u v) t) ↔
      t=date (deadline u v) ∧ Two.stopped p (final p s) := by
  rw [board,fires,total,verdict p s u v fit]

theorem result :
    Edge (run (board p s.pc u v) (ready u)) (port u v) .a (count (value u)) ∧
    (∃i,Edge (run (board p s.pc u v) (finishTick u v)) (origin (deadline u v) 120) .a i ∧
      output p s.pc (unpack i)=(final p s).pc) ∧
    (∀t,detector.fires (run (board p s.pc u v) t) ↔
      t=date (deadline u v) ∧ Two.stopped p (final p s)) :=
  ⟨(junction p s.pc u v).1,
    ⟨_,(terminal p s.pc u v).1,readout p s u v fit⟩,stopped p u v s fit⟩

end Rule30.LampStop.Octave.Three
