import Rule30.TrackSpoolForecastAlarm
import Rule30.TrackSpoolForecastCases

/-! The alarm distinguishes equal-length inputs to the same fixed
program. Both issue DecY, see zero, and take the flagged broadcast
lane. The difference is the program counter, not the tape geometry. -/
namespace Rule30.TrackSpool.Forecast.Cases
open DoubleRelay.Bobbin Track TritLatch
set_option Elab.async false
set_option maxHeartbeats 800000

theorem wordSize (b : Bool) (P : List Bool) (a : Alphabet Symbol) :
    (a.tape control P (mark true (frame b) ++ [.last])).length=
      5*P.length+84*a.B := by
  have e : (a.tape control P []).length=0 := rfl
  have y : control.flag (check (branch b) false true 1)=true := by rw [flags];rfl
  have n (x : Bool) (i : Fin 3) : control.flag (check (branch b) x false i)=false := by
    rw [flags,Bool.and_false]
  simp only [frame,mark,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Alphabet.tape_cons,List.length_append,Alphabet.block_length,e,Track.width,
    broadcast,y,n,↓reduceIte,Bool.false_eq_true]
  change P.length + (16*a.B + 2*a.B) + (P.length + (16*a.B+0) +
    (P.length+(16*a.B+0)+(P.length+(16*a.B+0)+(P.length+18*a.B+0))))=_
  omega

theorem size (b : Bool) : (tape b).length=
    5*(alphabet.program control).length+84*alphabet.B := by
  rw [tape,Alphabet.input,Alphabet.raw,wordSize]

theorem sameWidth (b : Bool) : (tape b).length=(tape false).length := by rw [size,size]

theorem sameEntry (b : Bool) : entry control (frame b)=.before := by
  simp [entry,Track.kind,frame,broadcast,flags]

theorem answer (b : Bool) :
    (⟨zero b,false,true,1,0⟩ : Symbol)=finalLetter ↔ b=true := by
  have q : (finish 0).pc=pc 173 (by decide) := Fin.ext exitPC
  have r : finalLetter=(⟨pc 173 (by decide),false,true,1,0⟩ : Symbol) := by
    change (⟨(finish 0).pc,false,true,1,0⟩ : Symbol)=_
    rw [q]
  rw [r];cases b <;> simp [zero,pc,Weave.Counter.Small.Letter.mk.injEq,Fin.ext_iff]

theorem bit (b : Bool) :
    (Herald.strip (tape b))[162321]?=some true ↔ b=true := by
  have h := literal (ready b) (loaded b)
  rw [detects,exit,Option.some.injEq,answer] at h
  exact h

theorem separation (b : Bool) (t : Nat) :
    pulse.fires (run (board (tape b)) t) ↔
      date (tape false).length≤t ∧ (t-date (tape false).length)%17=0 ∧ b=true := by
  rw [train,bit,sameWidth b]

end Rule30.TrackSpool.Forecast.Cases
