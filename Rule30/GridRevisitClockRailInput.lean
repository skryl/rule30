import Rule30.GridRevisitClockRailTrigger

/-!
The entire input differs from a periodic field at at most two neighboring
cells. No address or timing table is loaded. The scale sets the distance
from the input cells to the detector at sites −556 through 0.
-/
namespace Rule30.Grid.Revisit.ClockRail.Trigger
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

def origin (k : Nat) := 44254*k
def field (k : Nat) : Row := fun i => idle 3 (((↑(origin k):Int)-43-i)%713).toNat
def input (k : Nat) (a b : Bool) : Row := fun i =>
  if i=(↑(origin k):Int)+20 then a else if i=(↑(origin k):Int)+21 then b else field k i
def stage (k : Nat) (a b : Bool) := Rule30.run (input k a b) 27
def force (k : Nat) (a b d : Bool) : Row := fun i =>
  if i=(↑(origin k):Int)+18 then d else stage k a b i

theorem pins (k : Nat) (a b : Bool) :
    input k a b ((↑(origin k):Int)+20)=a ∧ input k a b ((↑(origin k):Int)+21)=b ∧
    ∀i : Int,i<(↑(origin k):Int)+20 ∨ (↑(origin k):Int)+21<i → input k a b i=field k i := by
  refine ⟨if_pos rfl,?_,?_⟩
  · rw [input,if_neg (by omega),if_pos rfl]
  intro i l
  rw [input,if_neg (by omega),if_neg (by omega)]

theorem cycle (k : Nat) (i : Int) : field k (i+713)=field k i := by
  rw [field,field,show ((↑(origin k):Int)-43-(i+713))%713=((↑(origin k):Int)-43-i)%713 by omega]

theorem untouched (k : Nat) : input k false false=field k := by
  funext i
  rw [input,field]
  split
  · rename_i e
    rw [e,show ((↑(origin k):Int)-43-((↑(origin k):Int)+20))%713=650 by omega]
    decide +kernel
  split
  · rename_i e
    rw [e,show ((↑(origin k):Int)-43-((↑(origin k):Int)+21))%713=649 by omega]
    decide +kernel
  rfl

theorem as_word (a b : Bool) : ∀i : Fin 102, (seed a b).testBit i.val=
    if i.val=39 then a else if i.val=38 then b else idle 3 (611+i.val) := by
  cases a <;> cases b <;> decide +kernel

theorem start (k : Nat) (a b : Bool) (r : Nat) :
    let x := snapshot (input k a b) (origin k+59+r)
    Window x r 102 (seed a b).testBit ∧ drop x (r+102)=idle 3 := by
  constructor
  · intro i l
    rw [snapshot,input,field,as_word a b ⟨i,l⟩]
    dsimp only
    simp only [show ((↑(origin k+59+r:Nat):Int)-↑(r+i:Nat)=(↑(origin k):Int)+20) ↔ i=39 by omega,
      show ((↑(origin k+59+r:Nat):Int)-↑(r+i:Nat)=(↑(origin k):Int)+21) ↔ i=38 by omega,
      show (((↑(origin k):Int)-43-((↑(origin k+59+r:Nat):Int)-↑(r+i:Nat)))%713).toNat=611+i by omega]
  funext i
  rw [drop,snapshot,input,if_neg (by omega),if_neg (by omega),field,idle,idle,
    show (((↑(origin k):Int)-43-((↑(origin k+59+r:Nat):Int)-↑(r+102+i:Nat)))%713).toNat%713=i%713 by omega]

theorem align (k : Nat) (a b : Bool) (r i : Nat) :
    steps (snapshot (input k a b) (origin k+59+r)) 27 (r+54+i)=
    snapshot (stage k a b) (origin k+32+r) (r+i) := by
  rw [view _ _ _ _ (by omega),snapshot,stage,
    show (↑(origin k+59+r:Nat):Int)+↑(27:Nat)-↑(r+54+i:Nat)=
      ((↑(origin k+32+r:Nat):Int):Int)-↑(r+i:Nat) by omega]

theorem ready (k : Nat) (a b : Bool) (r : Nat) :
    let x := snapshot (stage k a b) (origin k+32+r)
    Window x r 48 (core a b).testBit ∧ drop x (r+48)=Race.tail := by
  obtain ⟨g,z⟩ := start k a b r
  constructor
  · intro i l
    rw [←align]
    exact center (l:=48) 27 g i l
  funext i
  rw [drop,Nat.add_assoc r 48 i,←align,←Nat.add_assoc (r+54) 48 i,show r+54+48=r+102 by omega]
  exact congrFun (idle_step g z) i

theorem computed (k : Nat) (a b : Bool) :
    stage k a b ((↑(origin k):Int)+18)=(a && b) := by
  have e := (ready k a b 0).1 14 (by decide)
  rw [snapshot,show (↑(origin k+32+0:Nat):Int)-↑(0+14:Nat)=((↑(origin k):Int):Int)+18 by omega] at e
  exact e.trans (initial _ _).2

theorem ordinary (k : Nat) (a b : Bool) : force k a b (a && b)=stage k a b := by
  funext i
  rw [force]
  split
  · rename_i e
    rw [e,computed]
  rfl

theorem supply (k : Nat) (a b d : Bool) (h : (a || b)=true) :
    Launch (force k a b d) (origin k+32) 48 15 0 d := by
  have p (r : Nat) : drop (snapshot (force k a b d) (origin k+32+r)) (r+48)=Race.tail := by
    funext i
    rw [drop,snapshot,force,if_neg (by omega)]
    exact congrFun (ready k a b r).2 i
  constructor
  · intro r
    apply drive (a:=a) (b:=b) _ (p r) h
    intro i l
    have g := (ready k a b r).1 i l
    rw [snapshot] at g
    rw [snapshot,force,flips a b d ⟨i,l⟩,g]
    simp only [show (↑(origin k+32+r:Nat):Int)-↑(r+i:Nat)=(↑(origin k):Int)+18 ↔ i=14 by omega]
  exact ⟨0,p⟩

end Rule30.Grid.Revisit.ClockRail.Trigger
