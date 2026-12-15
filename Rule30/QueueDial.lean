import Rule30.WatchHeadCanalCode
import Rule30.CompassQueueBinaryPath

/-!
A stationary site reads the five consecutive ordinary ticks 11011.
The word ends on the generated marked bit itself. The silent branch
enters a 13-tick clock in the very same column.

There are two versions of the positive start. The direct version
changes just one data pin. The prepared version also changes the
west, so switching off the marked cell gives the entire silent row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial
open Tower.Sentry.Canal
open Ruler (frame)
open Fast (Top)
set_option exponentiation.threshold 600
open Watched.Control.Motion.Vault (Ray.walk)

def quiet := 0xbcc9be12ddccd1f644f6760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c
def prepared := 0xb97a8a598d72966657b3c581954232c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c

/-- The Boolean argument is the presence of a second, zero symbol. -/
def pack (prep more : Bool) :=
  if more then quiet else if prep then prepared else quiet ^^^ (1 <<< 474)
def start (prep more : Bool) := lay (-492) 0 (pack prep more)
def rays (more : Bool) : Nat := if more then 47 else 46

theorem east (prep more : Bool) : Top (start prep more) (-17) (rays more) := by
  have e : pack prep more >>> 474 = rays more := by
    cases prep <;> cases more <;> decide +kernel
  intro i
  rw [←e,Nat.testBit_shiftRight,start,show -17+↑i=(-492:Int)+1+↑(474+i:Nat) by omega,
    Tower.Sentry.Canal.upper]

theorem onePin (i : Int) :
    start false false i = (start false true i ^^ decide (i = -17)) := by
  simp only [start,pack,lay,Bool.false_eq_true,if_false,if_true]
  by_cases h : i ≤ -492
  · simp [h,show i ≠ -17 by omega]
  rw [if_neg h,if_neg h,Nat.testBit_xor,
    show 1 <<< 474 = (2:Nat)^474 by decide +kernel,Nat.testBit_two_pow]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp
  congr 1
  omega

private def base := 0x186f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c79fcadef734703d2108eb4c22f9ce94bb3b07397b
private def edge (more : Bool) := if more then base else base ^^^ (1 <<< 491)

private theorem arrival (more : Bool) :
    run (start true more) 17 = lay (-492) 17 (edge more) := by
  have h : inspect (fun _ y => y == edge more) 17 0 (pack true more) = true := by
    cases more <;> decide +kernel
  obtain ⟨_,y,q,r⟩ := inspected h (-492)
  rw [beq_iff_eq] at q
  exact q ▸ r

theorem veto (i : Int) :
    run (start true false) 17 i =
      (run (start true true) 17 i ^^ decide (i = 0)) := by
  rw [arrival,arrival]
  simp only [edge,lay,Bool.false_eq_true,if_false,if_true]
  by_cases h : i ≤ -492
  · simp [h,show i ≠ 0 by omega]
  rw [if_neg h,if_neg h,Nat.testBit_xor,
    show 1 <<< 491 = (2:Nat)^491 by decide +kernel,Nat.testBit_two_pow]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp
  congr 1
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem prefixBits : ∀ j : Fin 492,
    base.testBit j.val = Tower.Sentry.Canal.ground 5 (491-j.val) := by decide +kernel

theorem dock (prep : Bool) :
    run (start prep true) 17 = lay 0 5 24 := by
  rw [show start prep true = start true true by rfl, arrival]
  funext i
  by_cases l : i ≤ -492
  · have a : Lower (lay 0 5 24) (-492) 17 :=
      (lower 0 5 24).west.west.west.west.west.west.west.west.west.west.west.west
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i = -492 - ↑j := ⟨(-492-i).toNat,by omega⟩
    rw [lower,a]
  by_cases h : i ≤ 0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat, i = -492 + 1 + ↑j := ⟨(i+491).toNat,by omega⟩
    rw [Tower.Sentry.Canal.upper,lay,if_pos h,show (0-(-492+1+↑j:Int)).toNat=491-j by omega]
    exact prefixBits ⟨j,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i = 0 + 1 + ↑j := ⟨(i-1).toNat,by omega⟩
  rw [Tower.Sentry.Canal.upper,show (0:Int)+1+↑j=-492+1+↑(492+j:Nat) by omega,Tower.Sentry.Canal.upper,
    ←Nat.testBit_shiftRight,show edge true >>> 492 = 24 by decide +kernel]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial
