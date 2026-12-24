import Rule30.Period20MemoryBankCycle

/-! On the counter's single orbit, one selected trit meets an unbounded family of changing register bits. At each specified tap the XOR is a raw physical cell. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Bank
open Packet (Has trit)

variable (z y : Bool)

def distance (i : Nat) := (engine z y).tap i

theorem farther (i : Nat) :
    i≤distance z y i ∧ distance z y i<distance z y (i+1) :=
  ⟨(engine z y).distance i,(engine z y).grows i⟩

def joint (i m : Nat) := 24+(epoch i m+(engine z y).meet (distance z y i))
def location (i : Nat) : Int := Ruler.site (distance z y i)-19

theorem memory (i m : Nat) :
    frame (input z y) (24+epoch i m) (location z y i)=
      (frame (input z y) 24 (location z y i) ^^ decide (m%2=1)) := by
  rw [location,←aligned]
  have e := (engine z y).parity i m 0
  rw [Nat.add_zero,Ruler.origin] at e
  exact e

theorem read (i m : Nat) :
    frame (input z y) (joint z y i m) (location z y i)=
      (flag z y ^^ decide (m%2=1)) := by
  rw [location,joint,←aligned]
  exact (engine z y).xor_read i m

theorem within (i m : Nat) :
    24+epoch i m≤joint z y i m ∧ joint z y i m<24+epoch i (m+1) := by
  have a := (engine z y).before i
  have u : (engine z y).meet (distance z y i)<12*(beats*2^i) := by
    have v : (engine z y).meet ((engine z y).tap i)<(engine z y).spacing i := by omega
    exact v
  unfold joint epoch
  rw [Nat.mul_succ]
  omega

theorem localFlag (i m : Nat) :
    frame (input z y) (epoch i m+21) 16=flag z y := by
  rw [Ruler.add,Ruler.same (periodic z y i m) _ _ (by decide)]
  exact target z y

/-- A single fact about physical cells, with the original phases retained.
The early local gate and the trit are parallel functions of the inputs. -/
theorem combined (i m : Nat) :
    let g := frame (input z y) (epoch i m+21) 16
    let atTap := fun t => frame (input z y) t (location z y i)
    atTap (joint z y i m)=(g ^^ (atTap (24+epoch i m) ^^ atTap 24)) := by
  dsimp only
  rw [localFlag,read,memory]
  cases flag z y <;> cases decide (m%2=1) <;>
    cases frame (input z y) 24 (location z y i) <;> rfl

theorem separates (i m : Nat) :
    frame (input z y) (joint z y i m) (location z y i)≠
    frame (input z y) (joint z y i (m+1)) (location z y i) := by
  rw [read,read]
  intro eq
  have e := Bool.xor_right_inj.mp eq
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq] at e
  omega

end Bank

end Rule30.Period20.Memory
