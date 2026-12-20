import Rule30.LampStopMeterCompareSlot

/-!
A stream comparator with disjoint input fields. Position 0 is the
most significant digit. The two inputs can be written independently,
in either order, without knowing a single digit of the other one.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

namespace Field.Machine.Finite.Beacon.Compare
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Tape} {a b c : Bool} {k n m i d : Nat} {p q : Bits}

def edge (k : Nat) := 20+76*k

def board (p q : Bits) : Row := fun j =>
  if j≤20 then wallpaper j else
    let h := (j-21).toNat
    (mix (p (h/76)) (q (h/76))).testBit (75-h%76)

theorem west (p q : Bits) (j : Int) (h : j≤20) : board p q j=wallpaper j := by
  rw [board,if_pos h]

theorem read (p q : Bits) (k r : Nat) (h : r<76) :
    board p q (↑(edge k)+1+↑r)=(mix (p k) (q k)).testBit (75-r) := by
  rw [board,if_neg (by unfold edge;omega)]
  dsimp only
  rw [show ((↑(edge k):Int)+1+↑r-21).toNat/76=k by unfold edge;omega,
    show ((↑(edge k):Int)+1+↑r-21).toNat%76=r by unfold edge;omega]

theorem independent (p q : Bits) (k r : Nat) (h : r<76) :
    board p q (↑(edge k)+1+↑r)=
      if 45≤r then (tile (p k)).testBit (75-r) else (tile (q k)).testBit (75-r) := by
  rw [read _ _ _ _ h]
  exact (by decide +kernel : ∀a b,∀i : Fin 76,(mix a b).testBit (75-i.val)=
    if 45≤i.val then (tile a).testBit (75-i.val) else (tile b).testBit (75-i.val)) (p k) (q k) ⟨r,h⟩

theorem pins (p q : Bits) (k : Nat) :
    board p q (↑(edge k)+69)=p k ∧ board p q (↑(edge k)+44)=q k := by
  rw [show (↑(edge k):Int)+69=↑(edge k)+1+↑(68:Nat) by omega,
    show (↑(edge k):Int)+44=↑(edge k)+1+↑(43:Nat) by omega,
    independent _ _ _ _ (by decide),independent _ _ _ _ (by decide)]
  cases p k <;> cases q k <;> decide

theorem plate (p q : Bits) (h : n+edge k+76=d) :
    Window (line (board p q) d) n 76 (mix (p k) (q k)).testBit := by
  intro j l
  rw [line,show (↑d:Int)-↑(n+j:Nat)=↑(edge k)+1+↑(75-j:Nat) by omega,
    read _ _ _ _ (by omega),show 75-(75-j)=j by omega]

theorem common {r s : Bits} (l : ∀j<k,p j=r j ∧ q j=s j)
    (z : Int) (h : z≤↑(edge k)) : board p q z=board r s z := by
  rw [board,board]
  split
  · rfl
  dsimp only
  have e := l ((z-21).toNat/76) (by unfold edge at h;omega)
  rw [e.1,e.2]

theorem periodic (p q : Bits) (k m : Nat)
    (a : ∀j,k≤j → p (j+m)=p j) (b : ∀j,k≤j → q (j+m)=q j)
    (z : Int) (l : ↑(edge k)<z) : board p q (z+76*↑m)=board p q z := by
  unfold edge at l
  rw [board,board,if_neg (by omega),if_neg (by omega)]
  dsimp only
  rw [show (z+76*↑m-21).toNat/76=(z-21).toNat/76+m by omega,
      show (z+76*↑m-21).toNat%76=(z-21).toNat%76 by omega,a _ (by omega),b _ (by omega)]

end Field.Machine.Finite.Beacon.Compare

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
