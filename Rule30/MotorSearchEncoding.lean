import Rule30.MotorSearchCone

/-!
Six independent physical cells in a fixed finite launch. All assignments
use the same controller and the same two periodic exterior patterns.
A finite binary suffix may start at site 2231.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search

set_option exponentiation.threshold 2200

def blank : Pair := (false,false)

def boot (a b c : Pair) (u : Nat) :=
  0x800000000000000000000000000000000000000000002c900000011e2f3ffc98fca200000010800000000000000000000000000000000000000000004af0 +
  2^67*a.1.toNat + 2^87*a.2.toNat + 2^349*b.1.toNat +
  2^374*b.2.toNat + 2^618*c.1.toNat + 2^743*c.2.toNat + 2^2120*u

def launch (a b c : Pair) (u : Nat) := start 19 (boot a b c u)

theorem boot_low (a b c : Pair) (u : Nat) :
    boot a b c u%2^2120=boot a b c 0%2^2120 := by
  unfold boot
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_mul_mod_self_left]

theorem first_low (a b c : Pair) (u : Nat) :
    boot a b c u%2^293=boot a blank blank 0%2^293 := by
  unfold boot
  omega

set_option maxHeartbeats 1000000 in
private theorem raw (a b c : Pair) (u : Nat) :
    let w := boot a b c u
    w.testBit 67=a.1 ∧ w.testBit 87=a.2 ∧ w.testBit 349=b.1 ∧
    w.testBit 374=b.2 ∧ w.testBit 618=c.1 ∧ w.testBit 743=c.2 := by
  have h := boot_low a b c u
  dsimp only
  rw [mod_bits h (show 67<2120 by decide),mod_bits h (show 87<2120 by decide),
    mod_bits h (show 349<2120 by decide),mod_bits h (show 374<2120 by decide),
    mod_bits h (show 618<2120 by decide),mod_bits h (show 743<2120 by decide)]
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide +kernel

theorem inputs (a b c : Pair) (u : Nat) :
    let z := launch a b c u
    z 178=a.1 ∧ z 198=a.2 ∧ z 460=b.1 ∧ z 485=b.2 ∧ z 729=c.1 ∧ z 854=c.2 := by
  obtain ⟨p,q,r,s,t,v⟩ := raw a b c u
  exact ⟨(literal 19 _ 67).trans p,(literal 19 _ 87).trans q,
    (literal 19 _ 349).trans r,(literal 19 _ 374).trans s,
    (literal 19 _ 618).trans t,(literal 19 _ 743).trans v⟩

theorem suffix (a b c : Pair) (u i : Nat) :
    launch a b c u (2231+↑i)=u.testBit i := by
  have high : boot a b c u >>> 2120=u := by
    rw [Nat.shiftRight_eq_div_pow,boot]
    have p := Bool.toNat_le a.1
    have q := Bool.toNat_le a.2
    have r := Bool.toNat_le b.1
    have s := Bool.toNat_le b.2
    have t := Bool.toNat_le c.1
    have v := Bool.toNat_le c.2
    omega
  rw [launch,show 2231+↑i=(19:Int)+92+↑(2120+i:Nat) by omega,literal,
    ←Nat.testBit_shiftRight,high]

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
