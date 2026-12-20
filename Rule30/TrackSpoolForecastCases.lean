import Rule30.TrackSpoolForecastFixed

/-!
Two genuine check arrays for distinct labels of the same interpreter.
Both branch on the same zero Y. Their lengths and lane selections
agree. Only the first successor goes to the halt label.
-/
namespace Rule30.TrackSpool.Forecast.Cases
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def pc (n : Nat) (h : n<719) : Fin Universal.size := ⟨n,by rw [Universal.size_eq];exact h⟩
def branch (b : Bool) := if b then pc 61 (by decide) else pc 1 (by decide)
def next (b : Bool) := if b then pc 64 (by decide) else pc 16 (by decide)
def zero (b : Bool) := if b then pc 173 (by decide) else pc 35 (by decide)
def check (q : Fin Universal.size) (x y : Bool) (k : Fin 3) : Symbol := ⟨q,x,y,k,1⟩
def frame (b : Bool) : List Symbol :=
  let q := branch b
  [check q false true 1,check q false false 0,check q true false 2,check q false false 0]
def tape (b : Bool) := alphabet.input control (frame b)

theorem jump (b : Bool) : Universal.program (branch b)=.decY (next b) (zero b) := by
  cases b <;> decide +kernel

theorem physicalArray (b : Bool) :
    frame b=(Weave.Counter.pack 1
      (Weave.Counter.checked (⟨branch b,1,0⟩ : Two.Config (Fin Universal.size)) 1)).map
        Weave.Counter.Small.shrink := by
  cases b <;> decide +kernel

theorem broadcast (q : Fin Universal.size) (x y : Bool) (k : Fin 3) :
    control.kind (check q x y k)=.broadcast := rfl

theorem flags (b x y : Bool) (k : Fin 3) :
    control.flag (check (branch b) x y k)=(decide (k.val=1) && y) := by
  change (decide (k.val=1) &&
    if (Weave.Counter.order Universal.program (branch b)).useX then x else y)=_
  rw [Weave.Counter.order,jump]
  rfl

theorem ready (b : Bool) : Ready control (frame b) := by
  simp [Ready,frame,Track.kind,broadcast,Track.count,flags]

theorem exit (b : Bool) : (Track.step control (frame b))[0]?=
    some (⟨zero b,false,true,1,0⟩ : Symbol) := by
  have e : control.output true (check (branch b) false true 1)=
      [⟨zero b,false,true,1,0⟩] := by
    change [Weave.Counter.Small.shrink
      (Weave.Counter.check (Weave.Counter.order Universal.program (branch b)) true _)]=_
    rw [Weave.Counter.order,jump];rfl
  have a : (frame b).any control.flag=true := by simp [frame,flags]
  have g : Track.kind control (frame b)=.broadcast := rfl
  rw [Track.step,g,a]
  change ((frame b).flatMap (control.output true))[0]?=_
  rw [frame,List.flatMap_cons,e];rfl

theorem loaded (b : Bool) : Front alphabet control (frame b) (tape b) :=
  load _ _ (ready b).1

end Rule30.TrackSpool.Forecast.Cases
