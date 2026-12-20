import Rule30.GridRevisitVisitThreeController
import Rule30.GridRevisitPhaseInfluence

/-!
Fixed blocks shared by all eight raw inputs. The physical pair
drive at each block's western end is common through the tick
preceding the decision. Changing the generated high bit at tick 5
complements either decision, without changing that pair history.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Growth
set_option maxHeartbeats 85000000
set_option maxRecDepth 12000
set_option Elab.async false

inductive Mode where
  | wrap
  | high

/-- `accept` selects which value of the indicated bit to signal. -/
structure Choice where
  mode : Mode
  accept : Bool

namespace Choice

def ray (c : Choice) := match c.mode with | .wrap => 67 | .high => 68
def ticks (c : Choice) := c.ray-38

def block (c : Choice) := match c.mode with
  | .wrap => 0x101e74d + 2^29*(!c.accept).toNat
  | .high => 0x18f974f9 + 2^30*c.accept.toNat

def clock (c : Choice) := match c.mode with
  | .wrap => if c.accept then 0xd8d8db35b36e60 else 0x18d8d8e60e63b35
  | .high => if c.accept then 0x339833983399999 else 0x66cd66cd66ccccc

def bit (c : Choice) (k : Nat) := match c.mode with
  | .wrap => decide (k%8=7)
  | .high => (k+1).testBit 2

def startWord (c : Choice) (k : Nat) := word k ||| (c.block <<< 38)
def pilot (c : Choice) (t : Nat) := (c.clock >>> (2*t))%4

def evolve (p w : Nat) : Nat → Nat
  | 0 => w
  | i+1 => Repeat.nextBits (Dispatch.wire (8+(p+i))) (evolve p w i)

def ingress (c : Choice) (k t : Nat) := evolve 0 (c.startWord k) t
def exitWord (c : Choice) (k : Nat) (edit : Bool) :=
  c.ingress k 5 ^^^ (if edit then 2^37 else 0)
def egress (c : Choice) (k : Nat) (edit : Bool) (t : Nat) := evolve 5 (c.exitWord k edit) t
def pair (c : Choice) (w : Nat) := (w.testBit c.ray).toNat + 2*(w.testBit (c.ray-1)).toNat

theorem size (c : Choice) : 67≤c.ray ∧ c.ray≤68 := by
  rw [ray];cases c.mode <;> decide

theorem finite (c : Choice) (k : Fin 8) (e : Bool) :
    (∀i : Fin 5,c.pair (c.ingress k i)=c.pilot i) ∧
    (∀i : Fin (c.ticks-5),c.pair (c.egress k e i)=c.pilot (5+i.val)) ∧
    (c.egress k e (c.ticks-5)).testBit c.ray=(c.bit k ^^ e ^^ c.accept) := by
  revert k e
  rcases c with ⟨m,p⟩
  cases m <;> cases p <;> decide +kernel

theorem check (c : Choice) (k : Nat) (e : Bool) :
    (∀i<5,c.pair (c.ingress k i)=c.pilot i) ∧
    (∀i<c.ticks-5,c.pair (c.egress k e i)=c.pilot (5+i)) ∧
    (c.egress k e (c.ticks-5)).testBit c.ray=(c.bit k ^^ e ^^ c.accept) := by
  have bitEq : c.bit (k%8)=c.bit k := by
    rw [bit,bit]
    cases c.mode
    · simp
    have z := congrArg (fun n : Nat => n.testBit 2) (show (k%8+1)%2^3=(k+1)%2^3 by omega)
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true (by decide : 2<3),Bool.true_and] using z
  obtain ⟨u,v,w⟩ := c.finite ⟨k%8,by omega⟩ e
  simp only [ingress,egress,exitWord,startWord,modWord,bitEq] at u v w
  exact ⟨fun i l => u ⟨i,l⟩,fun i l => v ⟨i,l⟩,w⟩

end Choice
end Rule30.Grid.Revisit.Visit.Three.Overflow
