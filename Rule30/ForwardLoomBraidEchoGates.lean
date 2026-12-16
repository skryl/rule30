import Rule30.ForwardLoomBraidEchoInstall

/-! The two operations are genuine 22-cell commands. The first computes
the Boolean function with truth table 2. The second overwrites *every*
input with one and carries a separate free pin. -/
namespace Rule30.ForwardLoom.Braid.Echo
open Watched.Control
open Routing (Op)

def applyGate : Op := ⟨12,22,1710593,11⟩
def clearGate (s : Bool) : Op := ⟨12,22,791813 ^^^ s.toNat,11⟩

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

theorem safe : applyGate.Safe ∧ ∀s : Bool,(clearGate s).Safe := by
  have a : ∀i : Fin 1,∀j : Fin 4,applyGate.guard i.val j.val=true := by decide +kernel
  have b : ∀s : Bool,∀i : Fin 1,∀j : Fin 4,(clearGate s).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨⟨by decide,by decide,a⟩,fun s => ⟨by change 11≤12;decide,by change 22≤22;decide,b s⟩⟩

theorem verified : ∀a b s : Bool,∀e : Fin 4,
    applyGate.gate 9 (State.word ⟨a,true,false,b⟩)
      (State.word ⟨value a b,true,false,false⟩) e.val=true ∧
    (clearGate s).gate 9 (State.word ⟨a,true,false,b⟩)
      (State.word ⟨true,true,false,s⟩) e.val=true := by decide +kernel

theorem pins (a b s : Bool) (w : Seam.Word) (i : Int) :
    seed a b s w i=if i=55 then a else if i=47 then b else if i=3 then s
    else seed false false false w i := by
  have r : ∀x y z : Bool,∀k : Fin 59,
      (input x y z).testBit k.val=if k.val=54 then x else if k.val=46 then y else
        if k.val=2 then z else (input false false false).testBit k.val := by decide +kernel
  by_cases l : i≤0
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),seed,seed,
      Watched.Control.build,Watched.Control.build,if_pos l,if_pos l]
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=1+↑k := ⟨(i-1).toNat,by omega⟩
  rw [seed,seed,right,right]
  by_cases u : k<59
  · have e := r a b s ⟨k,u⟩
    simp only at e
    rw [e]
    simp only [show (1+↑k:Int)=55 ↔ k=54 by omega,show (1+↑k:Int)=47 ↔ k=46 by omega,
      show (1+↑k:Int)=3 ↔ k=2 by omega]
  have zero (x y z : Bool) : (input x y z).testBit k=false := by
    have h : ∀d e f : Bool,input d e f<2^59 := by decide +kernel
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h _ _ _)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),zero,zero]

variable (a b s u : Bool) (w : Seam.Word)

theorem initial :
    applyGate.Present (view (seed a b s w) 47) ∧
    Block (view (seed a b s w) 47) ⟨a,true,false,b⟩ := by
  have e : ∀x y z : Bool,∀k : Fin 22,
      applyGate.bits.testBit k.val=(input x y z).testBit (24+k.val) := by decide +kernel
  have r : ∀x y z : Bool,∀k : Fin 9,(State.word ⟨x,true,false,y⟩).testBit k.val=
      (input x y z).testBit (46+k.val) := by decide +kernel
  constructor
  · intro i l
    change i<22 at l
    change applyGate.bits.testBit i=seed a b s w (47+(-22+↑i))
    rw [seed,show (47:Int)+(-22+↑i)=1+↑(24+i:Nat) by omega,right]
    exact e _ _ _ ⟨i,l⟩
  intro i l
  rw [view,seed,show (47:Int)+(0+↑i)=1+↑(46+i:Nat) by omega,right]
  exact r _ _ _ ⟨i,l⟩

theorem second :
    (clearGate s).Present (view (gateRow a b s u w) 37) ∧
    Block (view (gateRow a b s u w) 37) ⟨value a b ^^ u,true,false,false⟩ := by
  have e : ∀x y z t : Bool,∀k : Fin 22,
      (clearGate z).bits.testBit k.val=(first x y z t).testBit (14+k.val) := by decide +kernel
  have r : ∀x y z t : Bool,∀k : Fin 9,
      (State.word ⟨value x y ^^ t,true,false,false⟩).testBit k.val=
        (first x y z t).testBit (36+k.val) := by decide +kernel
  constructor
  · intro i l
    change i<22 at l
    change (clearGate s).bits.testBit i=gateRow a b s u w (37+(-22+↑i))
    rw [gateRow,show (37:Int)+(-22+↑i)=1+↑(14+i:Nat) by omega,right]
    exact e _ _ _ _ ⟨i,l⟩
  intro i l
  rw [view,gateRow,show (37:Int)+(0+↑i)=1+↑(36+i:Nat) by omega,right]
  exact r _ _ _ _ ⟨i,l⟩

end Rule30.ForwardLoom.Braid.Echo
