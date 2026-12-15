import Rule30.MotorLoopCausal
import Rule30.QuickLibrarySteerHeard

/-!
A 13-cell program for each three-input truth table. Each integer below
holds one bit of all 256 programs. The kernel checks the programs against
all eight inputs in MotorProgramTable, independently of the search.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
open Plan.Packed

set_option exponentiation.threshold 1024

abbrev Mask := Fin 256
abbrev Input := Fin 8

/-- Lane m of column i is bit i of the program for truth mask m. -/
def planes : Nat :=
  0xfbffeb55ef2bff9fb871dc56e1cffffddfa8efeef6e7cff5bfe6aefbfbff76ff + 2^256 * (
  0x38d168051036f202b2e7ac012205203d37825d69d74798168845c88003abf819 + 2^256 * (
  0x029c405410404405aa108057002e9b2111221864d9400b808fc1c0815a5c4247 + 2^256 * (
  0x70e36a6f57e917c61d517f92cd775c18cc29e6021e9e207080cae507f1203489 + 2^256 * (
  0xd932c602cc01ba8162781325c06f2308c6b8909bcd0584dc666198c59086088c + 2^256 * (
  0x70b6de750dfeed574598d876fb3e7f7e2597c23042ba312b43d4369162de9f67 + 2^256 * (
  0x135e7c210dd866c7ec307c2168cdd145e75be9646bff8a0b9357e09309b58958 + 2^256 * (
  0x6544e580f0ca591f468974647246d6c1876960df207bd484c77104a910486364 + 2^256 * (
  0x031631d61b0bfd1a22060cea87b56286463c5d9c4a9d4f243407044b949979c1 + 2^256 * (
  0x02010227013118cb067930301de0e8e900261c1218054b0282f7092a29086304 + 2^256 * (
  0x010324200053049806100203040aa060110309281730b60d0022000082c28860 + 2^256 * (
  0x00000101040111c012122111002029000000060c4040c00086205040084028c8 + 2^256 * (
  0x000000080000000400000010004000c000000008040000000000000004800000))))))))))))

/-- Independent of the three-bit input. -/
def program (m : Mask) := pack (fun i => bit 256 planes i m.val) 13

def answer (m : Mask) (j : Input) := m.val.testBit j.val

def constant : Nat := 0x4bb2da2a27 + 2^84 * 0x406

def input (m : Mask) (j : Input) (u : Nat) :=
  constant + 2^148 * program m + 2^162 * j.val + 2^165 + 2^737 * u

def launch (m : Mask) (j : Input) (u : Nat) := start 19 (input m j u)

variable {m : Mask} {j : Input} {u : Nat}

theorem program_lt (m : Mask) : program m < 2^13 := pack_lt _ _

theorem low (m : Mask) (j : Input) (u : Nat) :
    load (input m j u) % 2^210 = load constant % 2^210 := by
  unfold load input
  omega

theorem program_part (m : Mask) (j : Input) (u : Nat) :
    (load (input m j u) >>> 210) % 2^13 = program m := by
  have := program_lt m
  rw [Nat.shiftRight_eq_div_pow]
  unfold input load constant frame fixed
  omega

theorem upper_part (m : Mask) (j : Input) (u : Nat) :
    (load (input m j u) >>> 223) % 2^576 = 2*j.val+16 := by
  have := program_lt m
  rw [Nat.shiftRight_eq_div_pow]
  unfold input load constant frame fixed
  omega

/-- Program and operand use separate literal sites. All cells from 848
onwards are free, with the same left plate and a blank far right. -/
theorem encoding (m : Mask) (j : Input) (u : Nat) :
    let x := launch m j u
    (∀ i : Nat, i < 13 → x (259 + ↑i) = (program m).testBit i) ∧
    (∀ i : Nat, i < 3 → x (273 + ↑i) = j.val.testBit i) ∧
    (∀ i : Nat, x (848 + ↑i) = u.testBit i) := by
  have bound := program_lt m
  have read (k i : Nat) :
      launch m j u (111+↑k+↑i) = (input m j u >>> k).testBit i := by
    rw [launch, Nat.testBit_shiftRight, ←literal 19,
      show (19 : Int)+92+↑(k+i:Nat)=111+↑k+↑i by omega]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [show (259:Int)=111+↑(148:Nat) by decide, read]
    apply mod_bits (n:=13) _ hi
    rw [Nat.shiftRight_eq_div_pow]
    unfold input constant
    omega
  · intro i hi
    rw [show (273:Int)=111+↑(162:Nat) by decide, read]
    apply mod_bits (n:=3) _ hi
    rw [Nat.shiftRight_eq_div_pow]
    unfold input constant
    omega
  · intro i
    rw [show (848:Int)=111+↑(737:Nat) by decide, read]
    have e : input m j u >>> 737 = u := by
      rw [Nat.shiftRight_eq_div_pow]
      unfold input constant
      omega
    rw [e]

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
