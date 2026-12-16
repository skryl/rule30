import Rule30.CyclicScanTripEdit
import Rule30.HiddenTileHollyNinePeriod

/-! Recover the exact three Trip signatures on a free western continuation.
The same final command and boundary pairs generate all rails. A returning
head can consume them in place of the ordinary Canal background. -/
namespace Rule30.CyclicScan.Shuttle
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
set_option Elab.async false

def socket (y : Row) : Row := fun i =>
  if i< -22 then Restart.under Trip.drive (-6) 16 (view y 6) i
  else (3645530:Nat).testBit (i+22).toNat

structure Port (x y : Row) (z : Bits) : Prop where
  western : LeftEq x y
  header : Has x 0 (Trip.width z) (Trip.word z)

variable {x y : Row} {z : Bits} {n : Nat}

theorem socketSame (h : Pins x n y) : Pins (socket x) (22+n) (socket y) := by
  intro i l u
  rw [socket,socket]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro j a b
    exact h _ (by omega) (by omega)
  rfl

def packed (p : Five.State) := join 1 22 3645530 (Five.packet p)
variable {p : Five.State}

theorem front (h : Five.Held x (socket y) p) : Has x (-22) 30 (packed p) := by
  have a : Has x (-22) 22 3645530 := by
    intro i l
    rw [h.base _ (by omega),socket,if_neg (by omega),show (-22+↑i+22:Int).toNat=i by omega]
  exact a.append (by rw [show (-22:Int)+↑(22:Nat)=0 by omega];exact h.data)

set_option maxHeartbeats 2000000 in
theorem pairs : ∀p : Five.State,∀j : Fin 4,∀t : Fin 16,
    Packet.agree 2 (Packet.evolve (join 1 30 (packed p) j.val) t.val) (Trip.drive t.val)=true := by
  decide +kernel

theorem western (h : Five.Held x (socket y) p) : LeftEq (after x 16 (-6)) y := by
  have a := front h
  have g (t : Nat) (l : t<16) : Strip (Ruler.frame x t) (-22) 2 (Trip.drive t) := by
    let j : Fin 4 := ⟨pack (fun i => x (-22+↑(30:Nat)+↑i)) 2,pack_lt _ _⟩
    have b : Has x (-22+↑(30:Nat)) 2 j.val := by
      intro i hi
      simp [j,pack_bit,hi]
    have u := ((a.append b).after (m:=2) t (by omega)).replace (by exact Nat.le_refl 2)
      (pairs p j ⟨t,l⟩)
    intro i hi
    rw [Ruler.frame,show -22+↑i+↑t= -22+↑t+↑i by omega]
    exact (u _ hi).symm
  have e := Restart.realized (x:=x) (j:=-6) (t:=0) (d:=16) (c:=Trip.drive) (y:=view y 6)
    (fun i l => by rw [run,h.base _ (by omega),socket,if_pos (by omega)])
    (fun t l => by rw [Nat.zero_add,show (-6:Int)-↑(16:Nat)-↑(0:Nat)= -22 by omega];exact g t l)
  intro i l
  rw [after,view,e _ (by omega),view,show (6:Int)+(-6+i)=i by omega]

theorem take (h : Five.Held x (socket y) (Trip.tag z)) : Port (after x 16 (-6)) y z := by
  refine ⟨western h,?_⟩
  have a := front h
  obtain ⟨l,c⟩ := Trip.pinTest z.1 z.2
  have u := Stride.sound a c
  rw [l,show (-22:Int)+↑(16:Nat)= -6 by omega] at u
  intro i hi
  rw [after,view,Int.zero_add]
  exact u i hi

theorem Port.rails (h : Port x y z) : x 0=(!z.1 && z.2) ∧ x 1=(!z.1) ∧ x 2=(!z.1 && !z.2) := by
  have c : 3≤Trip.width z := by rcases z with ⟨i,j⟩;cases i <;> cases j <;> decide
  have a : x 0=(Trip.word z).testBit 0 := (h.header 0 (by omega)).symm
  have b : x 1=(Trip.word z).testBit 1 := (h.header 1 (by omega)).symm
  have d : x 2=(Trip.word z).testBit 2 := (h.header 2 (by omega)).symm
  rw [a,b,d]
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> decide

end Rule30.CyclicScan.Shuttle
