import Rule30.CapturePreload

/-!
Convert the rightmost exposed bit directly to a canonical trit.
The same 36 receiver cells work for either value, with no restrictions
on the cells to its right. The adjacent packet belt is independent
of the bit and its complete right exterior.
-/
namespace Rule30.Capture
open Ruler Packet

def mask : Nat := 0x77a33874
def adapter (b : Bool) := if b then mask+2^36 else mask
def template : Row := fun j => mask.testBit j.toNat

private theorem checked : ∀ b : Bool,
    16≤(Weighted.chunk 37 (adapter b) 5).1 ∧
    agree 16 (Weighted.chunk 37 (adapter b) 5).2 (trit.state (TritLatch.stateBit (!b)))=true :=
  by decide +kernel

theorem convert {x : Row} {j : Int} (p : Has x j 36 mask) :
    Has (run x 15) (j+15) 16 (trit.state (TritLatch.stateBit (!x (j+36)))) := by
  have a : Has x j 37 (adapter (x (j+36))) := by
    intro i hi
    by_cases h : i<36
    · have c : ∀ k : Fin 36, ∀ b, (adapter b).testBit k.val=mask.testBit k.val := by
        decide +kernel
      exact (c ⟨i,h⟩ _).trans (p _ h)
    rw [show i=36 by omega]
    exact (show ∀ b, (adapter b).testBit 36=b by decide +kernel) _
  obtain ⟨u,v⟩ := checked (x (j+36))
  exact (Weighted.chunk_sound a 5 (by omega)).replace u v

def receiver (m : Nat) : Rail := fun i =>
  if i<36 then mask.testBit (35-i)
  else rewind template 15 (Runway.belt m) (i-36)

theorem constant (x : Row) (m : Nat) :
    Has (glue x (receiver m)) (-36) 36 mask := by
  intro i hi
  rw [glue,if_pos (by omega),receiver,if_pos (by omega),
     show 35-((-1:Int)-(-36+i)).toNat=i by omega]

theorem overlap (x : Row) (m : Nat) :
    ∀ j<0, frame (glue x (receiver m)) 15 (-36+j)=Runway.belt m (-1-j).toNat := by
  let a := shift (glue x (receiver m)) (-36)
  let b := glue template (rewind template 15 (Runway.belt m))
  have e (i : Int) (lo : i<36) : a i=b i := by
    by_cases v : 0≤i
    · have z := constant x m i.toNat (by omega)
      rw [show (-36:Int)+↑i.toNat= -36+i by omega] at z
      rw [show b i=mask.testBit i.toNat from if_neg (by omega)]
      exact z.symm
    dsimp only [a,b,shift,glue]
    rw [if_pos (by omega),if_pos (by omega),receiver,if_neg (by omega),
        show ((-1:Int)-(-36+i)).toNat-36=((-1:Int)-i).toNat by omega]
  intro j hj
  have q : frame a 15 j=frame b 15 j := light_cone (fun i _ hi => e i (by omega))
  rw [show a=shift (glue x (receiver m)) (-36) from rfl,moving,shift,
    show b=glue template (rewind template 15 (Runway.belt m)) from rfl,at_time] at q
  exact q.trans (if_pos hj)

def beltSize (m : Nat) := 326*m+TritLatch.extent (216*m)
def size (m : Nat) := 36+(beltSize m+143*15)

theorem long (m : Nat) : Tail (Runway.belt m) (beltSize m) := by
  intro i
  rw [beltSize,Runway.belt,if_neg (by omega),
    show 326*m+TritLatch.extent (216*m)+i-326*m=TritLatch.extent (216*m)+i by omega,
    TritLatch.outside]

theorem finite (m : Nat) : Tail (receiver m) (size m) := by
  intro i
  rw [size,receiver,if_neg (by omega),
    show 36+(beltSize m+143*15)+i-36=beltSize m+143*15+i by omega]
  exact (long m).rewind template 15 i

/-- Place the rightmost source bit at origin m plus 21. The trit
produced after fifteen ticks starts at origin m. -/
def pin (m : Nat) := TritLatch.origin m+21
def armed (x : Row) (m : Nat) := shift (glue x (receiver m)) (-pin m)

theorem linked (x : Row) (m : Nat) :
    Runway.Linked (run (armed x m) 15) m (!(x 0)) := by
  constructor
  · intro i
    have a := overlap x m (-1-i) (by omega)
    rw [show ((-1:Int)-(-1-↑i)).toNat=i by omega,frame] at a
    rw [armed,translate,shift,show -pin m+(TritLatch.origin m-1-↑i)=
      -36+(-1-↑i)+↑(15:Nat) by unfold pin;omega]
    exact a
  have p : Has (armed x m) (TritLatch.origin m-15) 36 mask := by
    intro i hi
    rw [armed,shift,show -pin m+(TritLatch.origin m-15+↑i)= -36+↑i by unfold pin;omega]
    exact constant x m _ hi
  have h := convert p
  have a : armed x m (TritLatch.origin m-15+36)=x 0 := by
    rw [armed,shift,show -pin m+(TritLatch.origin m-15+36)=0 by unfold pin;omega]
    rfl
  rw [a,Int.sub_add_cancel] at h
  exact h

end Rule30.Capture
