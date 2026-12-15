import Rule30.TwoReachRaceCarry

/-!
A timing bit and a carry are physically combined. A guarded carry
crosses a blank interval two rays per tick. An even separation writes
the XOR into the timing cell. An odd separation toggles the next
lower target precisely when the inputs are equal.
-/
namespace Rule30.Two.Reach.Race.Timed
open Ruler (frame)

def Corridor (x : Row) (i j : Int) (q c : Bool) :=
  i<j ∧ x i=q ∧ (∀ r, i<r → r<j → x r=false) ∧ x j=c ∧ x (j+1)=true

namespace Corridor

variable {x : Row} {i j : Int} {q c : Bool}

theorem advance (a : Corridor x i j q c) (g : i+2<j) :
    Corridor (frame x 1) i (j-2) q c := by
  obtain ⟨_,f,h,u,v⟩ := a
  refine ⟨by omega,?_,?_,?_,?_⟩
  · rw [Rotor.tick,f,h _ (by omega) (by omega),h _ (by omega) (by omega)]
    cases q <;> rfl
  · intro r lo hi
    rw [Rotor.tick,h _ (by omega) (by omega),h _ (by omega) (by omega),
      h _ (by omega) (by omega)]
    rfl
  · rw [Rotor.tick,h _ (by omega) (by omega),h _ (by omega) (by omega),
      Int.sub_add_cancel,u]
    cases c <;> rfl
  rw [Rotor.tick,h _ (by omega) (by omega),show j-2+1+2=j+1 by omega,v]
  simp

theorem approach (a : Corridor x i j q c) (t : Nat) (g : i+2*t<j) :
    Corridor (frame x t) i (j-2*t) q c := by
  induction t with
  | zero => simpa [Ruler.origin] using a
  | succ t ih =>
    rw [Ruler.add,show j-2*↑(t+1:Nat)=j-2*t-2 by omega]
    exact (ih (by omega)).advance (by omega)

def wait (i j : Int) := (j-i-1).toNat/2

def output (x : Row) (i j : Int) : Bool :=
  if (j-i)%2=0 then frame x (wait i j+1) i else
    !(frame x (wait i j) (i-1) ^^ frame x (wait i j+2) (i-1))

theorem even (a : Corridor x i j q c) (g : (j-i)%2=0) :
    frame x (wait i j+1) i=(q ^^ c) ∧ frame x (wait i j+1) (i+1)=true := by
  have l := a.1
  have h := a.approach (wait i j) (by unfold wait;omega)
  rw [show j-2*↑(wait i j)=i+2 by unfold wait;omega] at h
  obtain ⟨_,f,s,u,v⟩ := h
  rw [Ruler.add,Rotor.tick,f,s (i+1) (by omega) (by omega),u,Rotor.tick,
    s _ (by omega) (by omega),show i+1+2=i+2+1 by omega,v]
  simp

theorem odd (a : Corridor x i j q c) (g : (j-i)%2≠0) :
    frame x (wait i j+1) (i-1)=(frame x (wait i j) (i-1) ^^ (q || c)) ∧
    frame x (wait i j+2) (i-1)=(frame x (wait i j) (i-1) ^^ !(q ^^ c)) := by
  have l := a.1
  have h := a.approach (wait i j) (by unfold wait;omega)
  rw [show j-2*↑(wait i j)=i+1 by unfold wait;omega] at h
  obtain ⟨_,f,_,u,v⟩ := h
  have eq : frame x (wait i j+1) (i-1)=(frame x (wait i j) (i-1) ^^ (q || c)) := by
    rw [Ruler.add,Rotor.tick,Int.sub_add_cancel,show i-1+2=i+1 by omega,f,u]
  refine ⟨eq,?_⟩
  rw [show wait i j+2=wait i j+1+1 by omega,Ruler.add _ (wait i j+1),Rotor.tick,
    Int.sub_add_cancel,show i-1+2=i+1 by omega,eq,Ruler.add,Rotor.tick,Rotor.tick,
    show i+2=i+1+1 by omega,f,u,v]
  cases frame x (wait i j) (i-1) <;> cases q <;> cases c <;> rfl

theorem write (a : Corridor x i j q c) : output x i j=(q ^^ c) := by
  unfold output
  split
  · exact (a.even (by assumption)).1
  next g =>
    rw [(a.odd g).2]
    cases frame x (wait i j) (i-1) <;> cases q <;> cases c <;> rfl

end Corridor
end Rule30.Two.Reach.Race.Timed
