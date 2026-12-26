import Rule30.ComplexityBellRace

/-!
Past the last command only a bounded transition and a 14-periodic
supply remain. Their addressing needs one more comparison and a
residue modulo 67102, which is a multiple of both 14 and 9586.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor.Bell
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 3000000

def start (n : Nat) := 36+9586*n
def room (n : Nat) := 756+56*Program.pad n+18844

theorem small (n : Nat) : room n+4≤20668 := by
  unfold room Program.pad
  omega

theorem partition (n : Nat) : start n+room n=Program.wall n+18844 := by
  unfold room start Program.wall
  omega

def close (n i : Nat) : Bool :=
  if i<room n+4 then fillTrace Switch.two (Program.west n) (i%67102)
  else Cap.level 2 (i%67102+67102-room n)

theorem supply (v : List Bool) (i : Nat) :
    close v.length i=steps (Program.seed v) 2 (start v.length+i) := by
  have b := small v.length
  rw [close]
  split
  · rw [Nat.mod_eq_of_lt (show i<67102 by omega)]
    exact congrFun (Program.rest v).symm i
  obtain ⟨_,d⟩ := Program.ready v
  have h : drop (Program.seed v) (Program.wall v.length+18844)=stock := by
    rw [Rec.split,d,Rule30.Selector.Weighted.Receiver.tail]
  rw [show start v.length+i=start v.length+room v.length+(i-room v.length) by omega,
    partition,Cap.early h (by omega),Cap.level,Cap.level,
    show (i%67102+67102-room v.length)%14=(i-room v.length)%14 by omega]

theorem read (v : List Bool) (j : Nat) (l : start v.length≤j)
    (h : j<Program.size v.length) :
    Program.board v (↑(Program.anchor v.length)-↑j)=close v.length (j-start v.length) := by
  rw [supply,Nat.add_sub_of_le l]
  have a := Terminal.tap (Program.seed v) (Program.wall v.length) (Program.cap v.length)
    2 0 (↑(Program.anchor v.length)-↑j) (j:=j)
    (by unfold Program.size at h;omega) (by unfold Program.anchor;omega)
  exact a

end Field.Pair.Prime.Rotor.Bell
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
