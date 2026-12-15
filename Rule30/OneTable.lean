import Rule30.OneMeter
import Rule30.Plan.Pass

/-! Every parameter here is fixed by the tag table. The residue of
the queue end is tracked modulo a fixed block size. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (body data panel)
open ForwardTandem (opening)
open Plan (Target)
open Pulse (Word)

def unit (p : CTS.Program) := Tally.period (data p).length*8

theorem two (p : CTS.Program) : period p=2*unit p := by
  change Tally.period (data p).length*16=2*(Tally.period (data p).length*8)
  omega

theorem min_unit (p : CTS.Program) : 16≤unit p := by
  let n := (data p).length+2-3
  change 16≤2*2^n*8
  have := Nat.two_pow_pos n
  omega

variable (p : Target)

def block := 32*(p.width+2)*p.prog.size+1
def radix := 8^block p
abbrev Slot := Fin (block p)

theorem room : 32*(p.width+2)<block p := by
  have := Nat.le_mul_of_pos_right (32*(p.width+2)) p.prog.positive
  unfold block
  omega

theorem block_pos : 0<block p := Nat.lt_of_le_of_lt (Nat.zero_le _) (room p)

def slot (k : Nat) : Slot p := ⟨k%block p,Nat.mod_lt _ (block_pos p)⟩

def bump (x : Slot p) (v : Word) := slot p (x.val+v.length)

theorem bump_slot (k : Nat) (v : Word) : bump p (slot p k) v=slot p (k+v.length) :=
  Fin.ext (Nat.mod_add_mod ..)

def now (n : Nat) (w : Word) := unit p.prog*opening n w

def budget (r : Slot p) (b : Nat) := 32*(unit p.prog*(b*8^r.val))

def cost (b i : Nat) := 2*b*(4*i)

def size (n : Nat) (u : Word) := n+u.length

def spare (n : Nat) (u : Word) := size n u/block p

theorem error_bound (n : Nat) (u : Word) (l : size n u≤(p.width+2)*n) :
    32*spare p n u≤n := by
  have h := Nat.mul_div_le (size n u) (block p)
  have g := Nat.mul_le_mul_right (spare p n u) (Nat.le_of_lt (room p))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<p.width+2)
  rw [←Nat.mul_assoc,Nat.mul_comm (p.width+2) 32]
  exact Nat.le_trans g (Nat.le_trans h l)

end Rule30.One
