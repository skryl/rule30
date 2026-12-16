import Rule30.FlareMountAlarm

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

open Binary (State Move parse elapsed age)
def time (p : Program) (w : Word) (j : Nat) := period p*elapsed p w j
def moving (p q : Program) (w : Word) (j : Nat) :=
  frame ((code p q).row w) (time p w j)

variable {p : Program} (q : Program) {w : Word} {j k : Nat}

theorem film (p : Program) (w : Word) (j : Nat) :
    moving p q w j=(clock p q w).row (elapsed p w j) := by
  rw [moving,encoded];rfl

theorem atCommand (h : Focus.Path.live p w j) :
    let c := clock p q w
    let s := Focus.Path.state p w j
    Binary.State c s (elapsed p w j) ∧ parse c (raw p).length (moving p q w j) j s.tape=true ∧
    ((∃ d,Binary.Move c (shape p) (moving p q w j) d) ↔ ¬halted s) := by
  let c := clock p q w
  obtain ⟨a,b,u⟩ := Binary.reaches (c:=c) rfl h
  have z : Binary.State c (Focus.Path.state p w j) (elapsed p w j) := ⟨j,a,b,u⟩
  dsimp only
  rw [film]
  exact ⟨z,(Binary.parsed c b u _ _).mpr ⟨rfl,rfl⟩,
    (Binary.transition c (loaded p q w) z).1⟩

theorem stepAt (h : Focus.Path.live p w (j+1)) :
    let c := clock p q w
    ∃ d,0<d ∧ (∀ t,Binary.Move c (shape p) (moving p q w j) t ↔ t=d) ∧
      time p w j+period p*d=time p w (j+1) ∧
      Binary.State c (next (Focus.Path.state p w j)) (elapsed p w (j+1)) := by
  obtain ⟨_,_,d,u,v,r,g⟩ := Binary.move (loaded p q w) rfl h
  dsimp only
  rw [film]
  rw [r] at g
  exact ⟨d,u,v,by rw [time,time,←Nat.mul_add,r],g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
