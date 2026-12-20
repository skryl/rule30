import Rule30.LampStopMeterIntersectGate

/-!
The two input wires occupy disjoint blocks, each 20 cells wide.
In increasing site order the second input is at offsets 21 to 40
and the first at offsets 41 to 60, counting from 0.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

namespace Field.Machine.Finite.Beacon.Intersect
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Tape} {a b c : Bool} {k n m i d : Nat} {p q : Bits}

def edge (k : Nat) := 20+96*k

def board (p q : Bits) : Row := fun j =>
  if j≤20 then wallpaper j else
    let h := (j-21).toNat
    (mix (p (h/96)) (q (h/96))).testBit (95-h%96)

theorem west (p q : Bits) (j : Int) (h : j≤20) : board p q j=wallpaper j := by
  rw [board,if_pos h]

theorem read (p q : Bits) (k r : Nat) (h : r<96) :
    board p q (↑(edge k)+1+↑r)=(mix (p k) (q k)).testBit (95-r) := by
  rw [board,if_neg (by unfold edge;omega)]
  dsimp only
  rw [show ((↑(edge k):Int)+1+↑r-21).toNat/96=k by unfold edge;omega,
    show ((↑(edge k):Int)+1+↑r-21).toNat%96=r by unfold edge;omega]

theorem independent (p q : Bits) (k r : Nat) (h : r<96) :
    board p q (↑(edge k)+1+↑r)=
      if r<21 then (0x1f147c:Nat).testBit (20-r)
      else if r<41 then (port (!q k)).testBit (40-r)
      else if r<61 then (port (p k)).testBit (60-r)
      else (0x28f8a3e28:Nat).testBit (95-r) := by
  rw [read _ _ _ _ h]
  have e := fields (p k) (q k) ⟨95-r,by omega⟩
  simp only at e
  rw [e]
  repeat' first | rfl | omega | split | (congr 1 <;> omega)

theorem literals (p q : Bits) (k : Nat) :
    board p q (↑(edge k)+58)=p k ∧ board p q (↑(edge k)+41)=q k := by
  rw [show (↑(edge k):Int)+58=↑(edge k)+1+↑(57:Nat) by omega,
    show (↑(edge k):Int)+41=↑(edge k)+1+↑(40:Nat) by omega,
    read _ _ _ _ (by decide),read _ _ _ _ (by decide)]
  exact pins _ _

theorem plate (p q : Bits) (h : n+edge k+96=d) :
    Window (line (board p q) d) n 96 (mix (p k) (q k)).testBit := by
  intro j l
  rw [line,show (↑d:Int)-↑(n+j:Nat)=↑(edge k)+1+↑(95-j:Nat) by omega,
    read _ _ _ _ (by omega),show 95-(95-j)=j by omega]

theorem common {r s : Bits} (l : ∀j<k,p j=r j ∧ q j=s j)
    (z : Int) (h : z≤↑(edge k)) : board p q z=board r s z := by
  rw [board,board]
  split
  · rfl
  dsimp only
  have e := l ((z-21).toNat/96) (by unfold edge at h;omega)
  rw [e.1,e.2]

theorem periodic (p q : Bits) (k m : Nat)
    (a : ∀j,k≤j → p (j+m)=p j) (b : ∀j,k≤j → q (j+m)=q j)
    (z : Int) (l : ↑(edge k)<z) : board p q (z+96*↑m)=board p q z := by
  unfold edge at l
  rw [board,board,if_neg (by omega),if_neg (by omega)]
  dsimp only
  rw [show (z+96*↑m-21).toNat/96=(z-21).toNat/96+m by omega,
      show (z+96*↑m-21).toNat%96=(z-21).toNat%96 by omega,a _ (by omega),b _ (by omega)]

end Field.Machine.Finite.Beacon.Intersect

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
