import Rule30.CompassDuetEdit

/-!
A single effective encoding and a restartable event observer.
Each launch recovers its own board from the current physical row.
The observer sees no rank, initial payload or mode argument.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Ruler (frame)

def input (b : Bool) (p : Program) (x : Nat) :=
  Chime.input (Gray.state (entry p (2*x))) (header b)
def row (b : Bool) (p : Program) (x : Nat) := Chime.code.row (input b p x)

def returns (y : Row) : Nat → Nat → Prop
  | 0, t => t=0
  | i+1, t => ∃ r s, returns y i r ∧ event (frame y r) s=true ∧ t=r+s

def elapsed (b : Bool) (p : Program) (x i : Nat) := (device b).elapsed p x i

theorem prepared (b : Bool) (p : Program) (x : Nat) :
    row b p x=(device b).row (entry p (2*x)) := by
  rw [row,input,Chime.prepare,Gray.rankAt];rfl

theorem duration {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    elapsed b p x i=2048*(Chime.phase (state b p x i)-Chime.phase (entry p (2*x))) := by
  rw [elapsed,Panel.elapsed,Radix.Panel.span,mode,base h,spacing]

theorem reaches {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    i≤elapsed b p x i ∧
      frame (row b p x) (elapsed b p x i)=(device b).row (state b p x i) := by
  obtain ⟨u,_,e⟩ := (device b).reaches p x i
  rw [mode,base h] at e
  rw [prepared];exact ⟨u,e⟩

theorem recognizedReturns {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i t : Nat) :
    returns (row b p x) i t ↔ t=elapsed b p x i := by
  induction i generalizing t with
  | zero => rw [returns,duration h,base h,Nat.sub_self,Nat.mul_zero]
  | succ i ih =>
    have a := (device b).alarm p x i
    rw [mode] at a
    have g := (device b).more p x i
    rw [mode] at g
    rw [returns,elapsed,g]
    constructor
    · rintro ⟨r,s,u,v,e⟩
      have f := (ih r).mp u
      rw [f,(reaches h b i).2,event,detected,a] at v
      rw [e,f,of_decide_eq_true v];rfl
    intro e
    refine ⟨_,_,(ih _).mpr rfl,?_,e⟩
    rw [(reaches h b i).2,event,detected,a,decide_eq_true rfl]

theorem measurement {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    Chime.radius (state b p x i) (header b)=
      Chime.radius (entry p (2*x)) (header b)+2*elapsed b p x i := by
  have g := ((device b).reaches p x i).2.1
  rw [mode,base h] at g
  have u := Nat.mul_le_mul_left 2048 g
  have z : (Chime.device (header b)).P=2048 := spacing b
  rw [Chime.radius,Chime.radius,Chime.tick,Chime.tick,z,duration h,Nat.mul_sub]
  omega

theorem loop {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    let y := row b p x
    let t := elapsed b p x i
    let z := frame y t
    let n := state b p x i
    let v := state b p x (i+1)
    i≤t ∧ (∀ d, returns y i d ↔ d=t) ∧ z=(device b).row n ∧
      Chime.decode 7 (Chime.radius (entry p (2*x)) (header b)+2*t) z=
        (Gray.state n,header b) ∧
      (∀ d, event z d=decide (d=(device b).span n v)) ∧
      frame z ((device b).span n v)=(device b).row v := by
  obtain ⟨u,e⟩ := reaches h b i
  have a := (device b).alarm p x i
  have g := (device b).more p x i
  rw [mode] at a g
  dsimp only
  refine ⟨u,recognizedReturns h b i,e,?_,?_,?_⟩
  · rw [←measurement h,e]
    exact Chime.read _ (header b) (Nat.le_refl _)
  · intro d
    rw [event,e,detected];exact a d
  rw [←Ruler.add,elapsed,←g];exact (reaches h b (i+1)).2

end Rule30.Rotor.Front.Pair.Compass.Duet
