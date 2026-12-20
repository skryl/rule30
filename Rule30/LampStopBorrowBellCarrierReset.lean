import Rule30.LampStopBorrowBellCarrierField
import Rule30.Packet

/-!
The word 010 is a synchronizer when recovering sites toward
the west. It occurs in each of the 28 phases of this particular
carrier within 22 cells of the beginning of every block.
-/
namespace Rule30.LampStop.Borrow.Bell.Carrier
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 27000000
set_option maxRecDepth 12000

def Sync (x : Row) (i : Int) := x i=false ∧ x (i-1)=true ∧ x (i-2)=false
def Alike (x y : Row) (j : Int) := ∀i,i≤j → x i=y i
def edge (x : Row) (j : Int) := (x j,x j || x (j+1))
def back (v : Bool × Bool) (z : Bool) : Bool × Bool :=
  let a := z ^^ v.2
  (a,a || v.1)

private theorem rewind (x : Row) (i : Int) :
    edge x (i-1)=back (edge x i) (Rule30.step x i) := by
  simp [edge,back,Rule30.step,localRule]

variable {x y : Row} {j : Int} {a : Bool}

private theorem sync (h : Sync (Rule30.step x) j) : edge x (j-3)=(true,true) := by
  rw [show j-3=j-2-1 by omega,rewind,show j-2=j-1-1 by omega,rewind,rewind,
    show j-1-1=j-2 by omega,h.1,h.2.1,h.2.2]
  exact (by decide : ∀a b : Bool,back (back (back (a,a || b) false) true) false=(true,true)) (x j) (x (j+1))

theorem reset (h : Alike (Rule30.step x) (Rule30.step y) j) (s : Sync (Rule30.step y) j) :
    Alike x y (j-3) := by
  have q : Sync (Rule30.step x) j := by
    rw [Sync,h _ (by omega),h _ (by omega),h _ (by omega)]
    exact s
  have e (d : Nat) : edge x (j-3-↑d)=edge y (j-3-↑d) := by
    induction d with
    | zero => rw [Int.natCast_zero,Int.sub_zero,sync q,sync s]
    | succ d ih =>
      rw [show j-3-↑(d+1)=j-3-↑d-1 by omega,rewind,rewind y,ih,h _ (by omega)]
  intro i l
  have g := e (j-3-i).toNat
  rw [show j-3-↑(j-3-i).toNat=i by omega] at g
  exact congrArg Prod.fst g

private def whereAt (a : Bool) (t : Nat) : Nat :=
  let z := if a then 0x4069084733902301c8058d3329c813b82e else 0x84733902301c8058d3329c813b82e04069
  ((z >>> (5*t)) % 32)

private theorem found : ∀a : Bool,∀t : Fin 28,let d := whereAt a t.val
    d<20 ∧
    (seek (key a) d).1.testBit t.val=false ∧
    (seek (key a) (d+1)).1.testBit t.val=true ∧
    (seek (key a) (d+2)).1.testBit t.val=false := by
  decide +kernel

theorem pattern (a : Bool) (m t : Nat) :
    ∃i,radius a m-19≤i ∧ i≤radius a m ∧ Sync (run (reel a) t) i := by
  let d := whereAt a ((t+3*m)%28)
  obtain ⟨l,u,v,w⟩ := found a ⟨(t+3*m)%28,by omega⟩
  have q : d<20 := l
  have b (r : Nat) :
      run (reel a) t (radius a m-↑r)=(seek (key a) r).1.testBit ((t+3*m)%28) := by
    rw [radius,show port a-12994*↑m-↑r=port a-↑r-12994*↑m by omega,
      copies (seeded a) _ (by omega)]
    exact ((seeded a).traverse r (t+3*m)).1
  refine ⟨radius a m-↑d,by omega,by omega,?_⟩
  rw [Sync,show radius a m-↑d-1=radius a m-↑(d+1:Nat) by omega,
    show radius a m-↑d-2=radius a m-↑(d+2:Nat) by omega,
    b,b,b]
  exact ⟨u,v,w⟩

theorem pullback (a : Bool) (m t : Nat) (h : Alike (Rule30.step x) (run (reel a) (t+1)) (radius a m)) :
    Alike x (run (reel a) t) (radius a (m+1)) := by
  obtain ⟨i,l,u,s⟩ := pattern a m (t+1)
  have b : Alike (Rule30.step x) (Rule30.step (run (reel a) t)) i := fun j g=>h j (by omega)
  intro r e
  exact reset b s r (by unfold radius at *;omega)

end Rule30.LampStop.Borrow.Bell.Carrier
