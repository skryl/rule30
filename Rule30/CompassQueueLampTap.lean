import Rule30.CompassQueueSplice
import Rule30.Quad.GliderLampSignal

/-! One literal cell with any higher continuation, including a
generated Queue tap. The 34 cells directly below it are common
to both inputs. After sixteen ticks the two inputs occupy opposite
return modes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
open Packet Ruler Plan.Packed
open Quad.Glider.Courier (Below tick)
open ReturnMemory (Out)

def kept (n v : Nat) := if v.testBit (n-1) then n-1 else n-2

def width (n v : Nat) : Nat → Nat
  | 0 => n
  | t+1 => width (kept n v) (update 1 v) t

variable {x : Row} {j : Int} {n v : Nat}

theorem one (a : Has x j n v) :
    Has (frame x 1) j (kept n v) (update 1 v) := by
  intro i h
  have e := update_bit (L:=1) (i:=i) (j:=0) v
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at e
  rw [tick,show j+↑i+1=j+↑(i+1:Nat) by omega,
    show j+↑i+2=j+↑(i+2:Nat) by omega,e]
  unfold kept at h
  split at h
  · rename_i high
    rw [a i (by omega),a (i+1) (by omega)]
    by_cases b : i+2<n
    · rw [a _ b];rfl
    rw [localRule,←a (i+1) (by omega),show i+1=n-1 by omega,
      high,Bool.true_or,Bool.true_or]
  rw [a i (by omega),a (i+1) (by omega),a (i+2) (by omega)]
  rfl

theorem packet (a : Has x j n v) (t : Nat) :
    Has (frame x t) j (width n v t) (evolve v t) := by
  induction t generalizing n x v with
  | zero => simpa [width,evolve,origin] using a
  | succ t ih =>
    rw [width,evolve,show t+1=1+t by omega,add]
    exact ih (one a)

def guard : Nat := 0x186ffff9f
def packed (b : Bool) := join 1 34 guard b.toNat

theorem combine (a : Has x j 34 guard) :
    Has x j 35 (packed (x (j+34))) := by
  have b : Has x (j+↑(34:Nat)) 1 (x (j+34)).toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    change (x (j+34)).toNat.testBit 0=x (j+34)
    cases x (j+34) <;> rfl
  exact a.append b

private theorem accept {u : Nat} (c : Has x (j+1) 13 u)
    (b : Bool) (h : u<8192) (f : (ReturnMemory.outgoing b).testBit u=true) :
    Out x j b := by
  have e : Center.Reverse.word x (j+1) 13=u := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<13
    · rw [Center.word_bit _ _ g]
      exact (c i g).symm
    have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt g)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) a),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h a)]
  rw [Out,Center.Cycle.Member,e]
  exact f

theorem emission {b : Bool} (a : Has x j 35 (packed b)) :
    Out (frame x 16) (j-1) (!b) := by
  have v := packet a 16
  cases b
  · exact accept (u:=4521) (by rw [Int.sub_add_cancel]
                               exact v.replace (by decide +kernel) (by decide +kernel))
       _ (by decide) (by decide +kernel)
  have r : Has (frame x 16) j 12 3613 := v.replace (by decide +kernel) (by decide +kernel)
  let c := frame x 16 (j+↑(12:Nat))
  have t : Has (frame x 16) (j+↑(12:Nat)) 1 c.toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    change c.toNat.testBit 0=c
    cases c <;> rfl
  exact accept (u:=join 1 12 3613 c.toNat) (by rw [Int.sub_add_cancel];exact r.append t)
    _ (by cases c <;> decide +kernel) (by cases c <;> decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
