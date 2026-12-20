import Rule30.BobbinLogicTailTrioEnd

/-! Adding finite control tests modulo any integer coprime to five.
The initialization supplies one extra finite state, the residue of
the population. All later updates use only the chosen opcode and
the ordinary three-way branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Residue
open Tail Trio
set_option Elab.async false

structure Modulus where
  q : Nat
  coprime : q%5≠0

namespace Modulus
variable (m : Modulus)

theorem pos : 0<m.q := by have := m.coprime; omega

def reduce (n : Nat) : Fin m.q := ⟨n%m.q,Nat.mod_lt n m.pos⟩

private def coeff := match m.q%5 with
  | 1 => 4
  | 2 => 2
  | 3 => 3
  | _ => 1

def inverse := (1+m.q*m.coeff)/5

theorem witness : 5*m.inverse=1+m.q*m.coeff := by
  have := m.coprime
  unfold inverse coeff
  have h : m.q%5=1 ∨ m.q%5=2 ∨ m.q%5=3 ∨ m.q%5=4 := by omega
  rcases h with e|e|e|e <;> simp only [e] <;> omega

/-- Recover the residue of the quotient from the old residue and
the observed low digit. All arguments range over fixed finite sets. -/
def quotient (old : Fin m.q) (i : Site) :=
  m.reduce (m.inverse*(old.val+(m.q-1)*digit i))

theorem recover (x : Nat) (i : Site) :
    m.quotient (m.reduce (5*x+digit i)) i=m.reduce x := by
  apply Fin.ext
  change m.inverse*((5*x+digit i)%m.q+(m.q-1)*digit i)%m.q=x%m.q
  have h : 5*x+digit i+(m.q-1)*digit i=5*x+m.q*digit i := by
    rw [Nat.add_assoc,Nat.add_comm (digit i),←Nat.succ_mul,show (m.q-1).succ=m.q from Nat.sub_add_cancel m.pos]
  rw [←Nat.mul_mod_mod,Nat.mod_add_mod,h,Nat.add_mul_mod_self_left,
    Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_comm m.inverse,m.witness,Nat.add_mul,
    Nat.one_mul,Nat.mul_assoc,Nat.add_mul_mod_self_left]

def update (old : Fin m.q) (i : Site) (o : Factor.Op) :=
  m.reduce (Factor.eval o (m.quotient old i).val)

theorem correct (x : Nat) (i : Site) (o : Factor.Op) :
    m.update (m.reduce (5*x+digit i)) i o=m.reduce (Factor.eval o x) := by
  rw [update,recover]
  apply Fin.ext
  change (Factor.value o.scale*(x%m.q)+o.add)%m.q=(Factor.value o.scale*x+o.add)%m.q
  rw [←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]

end Modulus

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Residue
