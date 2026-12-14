import Rule30.CompassTritEdit
import Rule30.Packet

/-!
Kernel computations of the three fixed rays used for the small
empty-header tests. Each check is one packed interval of Rule 30.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Packet (Has evolve)
open Ruler (frame)

def plain : Panel := Sweep.device []
def seed (d : Nat) := 2^d ||| 2^(d+1)

theorem stripe (d t i : Nat) :
    (evolve (seed d) t).testBit i=frame plain.e.seed t (-(d:Int)+i) := by
  have h : Has plain.e.seed (-↑d) (i+1+2*t) (seed d) := by
    intro j _
    change _=HeadSplit.header 0 0 _
    rw [seed,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow,HeadSplit.header]
    by_cases u : j=d
    · simp [u];omega
    by_cases v : j=d+1
    · simp [v];omega
    rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega),decide_eq_false (by omega)]
    rfl
  rw [h.after (m:=i+1) t (Nat.le_refl _) i (by omega),frame]
  congr 1
  omega

theorem line {j d : Nat} (pos : 0<d) (h : evolve (seed d) (32*2^j)=seed d+1) :
    plain.tap j= -(d:Int) := by
  have m : Rightmost (frame plain.e.seed (32*2^j)) plain.e.seed (-↑d) := by
    constructor
    · have a := stripe d (32*2^j) 0
      have b := stripe d 0 0
      rw [h] at a
      rw [Ruler.origin,evolve] at b
      simp only [Int.natCast_zero,Int.add_zero] at a b
      rw [←a,←b,Nat.testBit_zero,Nat.testBit_zero]
      intro e
      have := decide_eq_decide.mp e
      omega
    intro r g
    let i := (r+d).toNat
    have p : 0<i := by unfold i;omega
    have a := stripe d (32*2^j) i
    have b := stripe d 0 i
    rw [h] at a
    rw [Ruler.origin,evolve] at b
    rw [show r= -(d:Int)+i by unfold i;omega,←a,←b]
    have u : seed d%2=0 := by
      have z : d≠0 := by omega
      have v : (seed d).testBit 0=false := by
        rw [seed,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow];simp [z]
      rw [Nat.testBit_zero] at v
      have := of_decide_eq_false v
      omega
    rw [show i=i-1+1 by omega,Nat.testBit_add_one,Nat.testBit_add_one,
      show (seed d+1)/2=seed d/2 by omega]
  have v := plain.cell 0 j
  rw [Nat.zero_add,Chime.Panel.fromSeed,Chime.Panel.fromSeed,Nat.mul_zero,Nat.zero_add,
    show plain.P=32 from rfl,Ruler.add] at v
  exact v.unique (Ruler.front m 1)

end Rule30.Rotor.Front.Pair.Compass.Trit
